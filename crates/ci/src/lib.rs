//! Owned GitHub Actions projection and event input preparation; no judgment or test discovery.
#[cfg(verus_keep_ghost)]
use super::{
    branch_creation, cache_action, full_profile as full, hex_content, hex_digit,
    incremental_receipts, initial_profile as initial, object_id, observed_field_equal,
    release_projection as release, units,
};
#[cfg(not(verus_keep_ghost))]
use verified_literals::observed_field_equal;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(not(verus_keep_ghost))]
pub const PACKAGE_VERSION: &str = env!("CARGO_PKG_VERSION");

use vstd::string::StringExecFns;

verus! {
pub(crate) enum ProjectionKind { Units, Release, CacheAction, Full, Check }

/// Missing, non-string and unknown schemas still go through the Check decoder.
pub(crate) fn projection_kind(schema:Option<&str>) -> (kind:ProjectionKind)
    ensures match schema {
        None => kind is Check,
        Some(s) => {
            if s@ == "chrono-github-units/v1"@ || s@ == "chrono-github-units/v2"@ { kind is Units }
            else if s@ == "chrono-github-release/v1"@ || s@ == "chrono-github-release/v2"@ { kind is Release }
            else if s@ == "chrono-github-cache-actions/v1"@ { kind is CacheAction }
            else if s@ == "chrono-github-full-ci/v2"@ { kind is Full }
            else { kind is Check }
        },
    },
{
    let Some(s) = schema else { return ProjectionKind::Check; };
    if str::eq(s,units::SCHEMA) || str::eq(s,units::FULL_SCHEMA) { ProjectionKind::Units }
    else if str::eq(s,release::SCHEMA) || str::eq(s,release::UNITS_SCHEMA) { ProjectionKind::Release }
    else if str::eq(s,cache_action::SCHEMA) { ProjectionKind::CacheAction }
    else if str::eq(s,full::SCHEMA) { ProjectionKind::Full }
    else { ProjectionKind::Check }
}

pub(crate) fn release_path(path:&str) -> (out:Result<(),&'static str>)
    ensures if cache_action::path_part(path.spec_bytes(),0,".chrono-harness/".spec_bytes()) {
        out is Ok
    } else { out matches Err(e) && e@ == "release configuration must belong to .chrono-harness"@ },
{
    if cache_action::has_part(path.as_bytes(),0,".chrono-harness/".as_bytes()) { Ok(()) }
    else { Err("release configuration must belong to .chrono-harness") }
}

pub(crate) open spec fn action_ref(parts:Option<(&str,&str)>, repo:&str) -> bool {
    parts matches Some((owner, pin)) && owner@ == repo@ &&
        pin.spec_bytes().len() == 40 && object_id(pin.spec_bytes())
}

pub(crate) fn check_action(parts:Option<(&str,&str)>, repo:&str) -> (out:Result<(),String>)
    ensures if action_ref(parts,repo) { out is Ok }
        else { out matches Err(e) && e@ == "expected pinned "@ + repo@ + "@full-commit"@ },
{
    if let Some((owner,pin)) = parts {
        if str::eq(owner,repo) && branch_creation::github_oid(pin) { return Ok(()); }
    }
    Err(String::from_str("expected pinned ").concat(repo).concat("@full-commit"))
}

pub(crate) fn checked_pins<T,F:FnOnce()->Result<T,String>>(
    checkout:Option<(&str,&str)>, upload:Option<(&str,&str)>, next:F,
) -> (out:Result<T,String>)
    requires action_ref(checkout,"actions/checkout") && action_ref(upload,"actions/upload-artifact")
        ==> next.requires(()),
    ensures if !action_ref(checkout,"actions/checkout") {
        out matches Err(e) && e@ == "expected pinned "@ + "actions/checkout"@ + "@full-commit"@
    } else if !action_ref(upload,"actions/upload-artifact") {
        out matches Err(e) && e@ == "expected pinned "@ + "actions/upload-artifact"@ + "@full-commit"@
    } else { next.ensures((),out) },
{
    check_action(checkout,"actions/checkout")?;
    check_action(upload,"actions/upload-artifact")?;
    next()
}
fn artifact_hidden_files(enabled: bool) -> (yaml:&'static str)
    ensures yaml@ == if enabled { "          include-hidden-files: true\n"@ } else { ""@ },
{
    if enabled { "          include-hidden-files: true\n" } else { "" }
}

pub(crate) fn uses_event_default(branches: &[String]) -> (selected: bool)
    ensures selected == event_default(branches@),
{
    allocation::names_batch(branches, ":default")
}

/// Literal branch names use the GitHub expression escape for a single quote.
pub(crate) open spec fn event_literal(chars: Seq<char>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { Seq::empty() }
    else {
        let c = chars[n - 1];
        let prefix = event_literal(chars, n - 1).push(c);
        if c == '\'' { prefix.push(c) } else { prefix }
    }
}

fn append_event_literal(out: &mut String, value: &str)
    ensures final(out)@ == old(out)@ + event_literal(value@, value@.len() as int),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = value.chars();
    let ghost mut n = 0int;
    loop
        invariant
            0 <= n <= value@.len(), chars.remaining() == value@.skip(n),
            out@ == old(out)@ + event_literal(value@, n),
        decreases value@.len() - n,
    {
        match chars.next() {
            None => { return; }
            Some(c) => {
                out.push(c);
                if c == '\'' { out.push(c); }
                assert(out@ =~= old(out)@ + event_literal(value@, n + 1)) by {
                    reveal_with_fuel(event_literal, 2);
                }
                proof {
                    value@.lemma_seq_skip_skip(n);
                    n = n + 1;
                }
            }
        }
    }
}

pub(crate) open spec fn branch_predicate(name: Seq<char>, branch: Seq<char>) -> Seq<char> {
    name + " == "@ + if branch == ":default"@ {
        "github.event.repository.default_branch"@
    } else {
        "'"@ + event_literal(branch, branch.len() as int) + "'"@
    }
}

pub(crate) open spec fn branch_predicates(name: Seq<char>, branches: Seq<String>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { Seq::empty() }
    else {
        let sep = if n == 1 { Seq::empty() } else { " || "@ };
        branch_predicates(name, branches, n - 1) + sep
            + branch_predicate(name, branches[n - 1]@)
    }
}

pub(crate) open spec fn event_clause(push: bool, branches: Seq<String>) -> Seq<char> {
    if event_default(branches) {
        (if push { " && (github.event_name != 'push' || "@ }
         else { " && (github.event_name != 'pull_request' || "@ }) +
        branch_predicates(if push { "github.ref_name"@ } else { "github.base_ref"@ },
            branches, branches.len() as int) + ")"@
    } else { Seq::empty() }
}

fn render_event_clause(push: bool, branches: &[String]) -> (out: String)
    ensures out@ == event_clause(push, branches@),
{
    if !uses_event_default(branches) {
        return String::new();
    }
    let prefix = if push { " && (github.event_name != 'push' || " }
        else { " && (github.event_name != 'pull_request' || " };
    let name = if push { "github.ref_name" } else { "github.base_ref" };
    let mut out = prefix.to_owned();
    let mut i = 0;
    while i < branches.len()
        invariant i <= branches.len(),
            prefix@ == if push { " && (github.event_name != 'push' || "@ }
                else { " && (github.event_name != 'pull_request' || "@ },
            name@ == if push { "github.ref_name"@ } else { "github.base_ref"@ },
            event_default(branches@),
            out@ == prefix@ + branch_predicates(name@, branches@, i as int),
        decreases branches.len() - i,
    {
        let ghost before = out@;
        if i != 0 { out.push_str(" || "); }
        assert(out@ =~= before + (if i == 0 { Seq::empty() } else { " || "@ }));
        let ghost beginning = out@;
        out.push_str(name);
        out.push_str(" == ");
        let branch = branches[i].as_str();
        if str::eq(branch, ":default") {
            out.push_str("github.event.repository.default_branch");
        } else {
            out.push_str("'");
            append_event_literal(&mut out, branch);
            out.push_str("'");
        }
        assert(branch@ == branches@[i as int]@);
        assert(out@ =~= beginning + branch_predicate(name@, branch@));
        assert(branch_predicates(name@, branches@, i + 1) =~=
            branch_predicates(name@, branches@, i as int)
            + (if i == 0 { Seq::empty() } else { " || "@ })
            + branch_predicate(name@, branch@))
            by { reveal_with_fuel(branch_predicates, 2); }
        assert(out@ =~= prefix@ + branch_predicates(name@, branches@, i + 1));
        i += 1;
    }
    out.push_str(")");
    out
}

pub(crate) fn workflow_event_condition(push: &[String], pull: &[String]) -> (out: String)
    ensures out@ == "github.event.deleted != true"@ + event_clause(true, push@) + event_clause(false, pull@),
{
    let mut out = "github.event.deleted != true".to_owned();
    let push = render_event_clause(true,push);
    let pull = render_event_clause(false,pull);
    out.push_str(push.as_str());
    out.push_str(pull.as_str());
    out
}

pub(crate) const WORKFLOW_DISPATCH: &str = r#"  workflow_dispatch:
    inputs:
      base:
        description: Full base commit OID (omit only with initial)
        required: false
        type: string
      candidate:
        description: Full candidate commit OID
        required: true
        type: string
      initial:
        description: Explicit parentless initial inventory
        required: true
        default: false
        type: boolean
"#;

fn workflow_branches<'a,F: Fn(&'a [String]) -> String>(branches: &'a [String], encode: &F)
    -> (out: String)
    requires !event_default(branches@) ==> encode.requires((branches,)),
    ensures if event_default(branches@) { out@ == "[\"**\"]"@ }
        else { encode.ensures((branches,),out) },
{
    if uses_event_default(branches) { "[\"**\"]".to_owned() } else { encode(branches) }
}

pub(crate) open spec fn event_default(branches: Seq<String>) -> bool {
    exists|i:int| 0 <= i < branches.len() && #[trigger] branches[i]@ == ":default"@
}

#[verifier::prophetic]
pub(crate) open spec fn header_branch<'a,F: Fn(&'a [String]) -> String>(branches: &'a [String], encode: &F, text: String) -> bool {
    if event_default(branches@) { text@ == "[\"**\"]"@ } else { encode.ensures((branches,),text) }
}

fn workflow_permissions(read_actions: bool) -> (out: &'static str)
    ensures out@ == if read_actions { "permissions:\n  contents: read\n  actions: read\n"@ }
        else { "permissions:\n  contents: read\n"@ },
{
    if read_actions { "permissions:\n  contents: read\n  actions: read\n" }
    else { "permissions:\n  contents: read\n" }
}

pub(crate) fn workflow_header_text<'a,F: Fn(&'a [String]) -> String>(
    marker: &str, name: &str, reuse: bool, collect: bool, read_actions: bool,
    push: &'a [String], pull: &'a [String], encode: F,
) -> (out: String)
    requires !reuse && !event_default(push@) ==> encode.requires((push,)),
        !reuse && !event_default(pull@) ==> encode.requires((pull,)),
    ensures if reuse {
        out@ == marker@ + "name: "@ + name@ + "\non:\n  workflow_call:\n"@
            + (if read_actions { "permissions:\n  contents: read\n  actions: read\n"@ }
                else { "permissions:\n  contents: read\n"@ })
    } else {
        exists|p:String,q:String| #[trigger] header_branch(push,&encode,p) &&
            #[trigger] header_branch(pull,&encode,q) &&
            out@ == marker@ + "name: "@ + name@ + "\non:\n  push:\n    branches: "@ + p@
                + "\n  pull_request:\n    branches: "@ + q@ + "\n"@
                + (if collect { ""@ } else { WORKFLOW_DISPATCH@ })
                + (if read_actions { "permissions:\n  contents: read\n  actions: read\n"@ }
                    else { "permissions:\n  contents: read\n"@ })
    },
{
    let mut out = marker.to_owned();
    out.push_str("name: ");
    out.push_str(name);
    let permissions = workflow_permissions(read_actions);
    if reuse {
        out.push_str("\non:\n  workflow_call:\n");
        out.push_str(permissions);
        return out;
    }
    let p = workflow_branches(push, &encode);
    let q = workflow_branches(pull, &encode);
    assert(header_branch(push,&encode,p));
    assert(header_branch(pull,&encode,q));
    out.push_str("\non:\n  push:\n    branches: ");
    out.push_str(p.as_str());
    out.push_str("\n  pull_request:\n    branches: ");
    out.push_str(q.as_str());
    out.push_str("\n");
    let manual = if collect { "" } else { WORKFLOW_DISPATCH };
    out.push_str(manual);
    out.push_str(permissions);
    assert(out@ =~= marker@ + "name: "@ + name@ + "\non:\n  push:\n    branches: "@ + p@
                + "\n  pull_request:\n    branches: "@ + q@ + "\n"@
                + (if collect { ""@ } else { WORKFLOW_DISPATCH@ }) + permissions@);
    assert(exists|s:String,t:String| #[trigger] header_branch(push,&encode,s) &&
        #[trigger] header_branch(pull,&encode,t) &&
        out@ == marker@ + "name: "@ + name@ + "\non:\n  push:\n    branches: "@ + s@
                + "\n  pull_request:\n    branches: "@ + t@ + "\n"@
                + (if collect { ""@ } else { WORKFLOW_DISPATCH@ }) + permissions@) by {
        assert(header_branch(push,&encode,p) && header_branch(pull,&encode,q));
    }
    out
}

pub(crate) fn workflow_checkout_ref(scoped: bool, reusable: bool) -> (reference: &'static str)
    ensures reference@ == if scoped { "github.sha"@ }
        else if reusable { "github.event_name == 'workflow_dispatch' && github.event.inputs.candidate || github.sha"@ }
        else { "inputs.candidate || github.sha"@ },
{
    if scoped { "github.sha" }
    else if reusable { "github.event_name == 'workflow_dispatch' && github.event.inputs.candidate || github.sha" }
    else { "inputs.candidate || github.sha" }
}

pub(crate) fn workflow_credential(scope: Option<&units::Scope>) -> (env: &'static str)
    ensures env@ == if scope matches Some(units::Scope::Collect { .. }) {
        "          GH_TOKEN: ${{ github.token }}\n"@
    } else { ""@ },
{
    if matches!(scope, Some(units::Scope::Collect { .. })) {
        "          GH_TOKEN: ${{ github.token }}\n"
    } else { "" }
}

pub(crate) fn separate_failed_upload<'a>(directory: Option<&'a str>, normal: &str) -> (selected: Option<&'a str>)
    ensures selected == match directory { Some(path) if path@ != normal@ => Some(path), _ => None },
{
    match directory { Some(path) if !str::eq(path,normal) => Some(path), _ => None }
}

pub(crate) enum WorkflowCommand<'a> {
    All,
    Unit(&'a str),
    Collect,
    CollectWhen(&'a str),
}

pub(crate) fn workflow_command<'a>(scope:Option<&'a units::Scope>, alternate:Option<&'a str>)
    -> (command:WorkflowCommand<'a>)
    ensures match scope {
        None => command is All,
        Some(units::Scope::Unit { unit }) => command matches WorkflowCommand::Unit(u) && u@ == unit@,
        Some(units::Scope::Collect { .. }) => if alternate is Some {
            command matches WorkflowCommand::CollectWhen(p) && p == alternate.unwrap()
        } else { command is Collect },
    },
{
    match scope {
        None => WorkflowCommand::All,
        Some(units::Scope::Unit { unit }) => WorkflowCommand::Unit(unit.as_str()),
        Some(units::Scope::Collect { .. }) => match alternate {
            None => WorkflowCommand::Collect,
            Some(output) => WorkflowCommand::CollectWhen(output),
        },
    }
}

pub(crate) fn workflow_delivery_scope(scope:Option<&units::Scope>) -> (name:&str)
    ensures name@ == match scope {
        None => "all"@,
        Some(units::Scope::Unit { unit }) => unit@,
        Some(units::Scope::Collect { .. }) => "collect"@,
    },
{
    match scope {
        None => "all",
        Some(units::Scope::Unit { unit }) => unit.as_str(),
        Some(units::Scope::Collect { .. }) => "collect",
    }
}

pub(crate) fn retention_target<'a>(
    profile: &'a str, scope: Option<&'a units::Scope>, standalone: Option<(&'a str, &'a str)>,
) -> (out:((&'a str,&'a str),Option<(&'a str,&'a str)>))
    ensures out.0.0 == profile,
        out.0.1@ == match scope {
            None => "all"@,
            Some(units::Scope::Unit { unit }) => unit@,
            Some(units::Scope::Collect { .. }) => "collect"@,
        },
        out.1 == standalone,
{
    ((profile,workflow_delivery_scope(scope)),standalone)
}

pub(crate) fn selected_cache_job<P,T,V,B>(
    render:Result<T,String>, policy:Option<&P>, validate:V, apply:B,
) -> (out:Result<T,String>)
    where V:FnOnce(&P)->Result<(),String>, B:FnOnce(T,Option<&P>)->Result<T,String>,
    requires forall|p:&P| policy==Some(p) && render is Ok ==> #[trigger] validate.requires((p,)),
        forall|t:T| render==Ok(t) && (policy is None || validate.ensures((policy.unwrap(),),Ok(())))
           ==> #[trigger] apply.requires((t,policy)),
    ensures match render {
        Err(e) => out==Err::<T,String>(e),
        Ok(body) => (out matches Err(e) && policy is Some && validate.ensures((policy.unwrap(),),Err(e))) ||
            (policy is None || validate.ensures((policy.unwrap(),),Ok(()))) && apply.ensures((body,policy),out),
    },
{
    let job = render?;
    if let Some(cache) = policy {
        let checked = validate(cache);
        assert(validate.ensures((cache,),checked));
        checked?;
    }
    let output = apply(job,policy);
    assert(apply.ensures((job,policy),output));
    output
}


#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy))]
#[derive(PartialEq, Eq)]
pub(crate) enum WorkflowPolicyStep { Provider, Preparation, Paths, Ownership, Artifacts, Facts, Inventory, Settings, Branches, Baselines }

pub(crate) fn workflow_policy_order() -> (steps:[WorkflowPolicyStep;10])
    ensures steps@ == seq![WorkflowPolicyStep::Provider, WorkflowPolicyStep::Preparation, WorkflowPolicyStep::Paths, WorkflowPolicyStep::Ownership, WorkflowPolicyStep::Artifacts, WorkflowPolicyStep::Facts, WorkflowPolicyStep::Inventory, WorkflowPolicyStep::Settings, WorkflowPolicyStep::Branches, WorkflowPolicyStep::Baselines],
{
    [WorkflowPolicyStep::Provider, WorkflowPolicyStep::Preparation, WorkflowPolicyStep::Paths, WorkflowPolicyStep::Ownership, WorkflowPolicyStep::Artifacts, WorkflowPolicyStep::Facts, WorkflowPolicyStep::Inventory, WorkflowPolicyStep::Settings, WorkflowPolicyStep::Branches, WorkflowPolicyStep::Baselines]
}


fn path_starts(path: &str, prefix: &str) -> (out: bool)
    ensures out == cache_action::path_part(path.spec_bytes(), 0, prefix.spec_bytes()),
{
    cache_action::has_part(path.as_bytes(), 0, prefix.as_bytes())
}

fn path_ends(path: &str, suffix: &str) -> (out: bool)
    ensures out == cache_action::path_part(path.spec_bytes(),
        path.spec_bytes().len() - suffix.spec_bytes().len(), suffix.spec_bytes()),
{
    let path = path.as_bytes();
    let suffix = suffix.as_bytes();
    path.len() >= suffix.len() && cache_action::has_part(path, path.len() - suffix.len(), suffix)
}

fn workflow_path_policy(path: &str) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (
        cache_action::path_part(path.spec_bytes(),0,".github/workflows/".spec_bytes()) &&
        cache_action::path_part(path.spec_bytes(),
            path.spec_bytes().len()-".yml".spec_bytes().len(),".yml".spec_bytes())),
        out is Err ==> out == Err::<(),&str>("workflow must be .github/workflows/*.yml"),
{
    if path_starts(path, ".github/workflows/") && path_ends(path, ".yml") { Ok(()) }
    else { Err("workflow must be .github/workflows/*.yml") }
}

pub(crate) fn workflow_provider(schema: &str, facts: Option<&str>) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (schema@ == "chrono-github-ci/v4"@ && facts is Some),
        out is Err ==> out == Err::<(),&str>("unsupported CI provider/schema"),
{
    if str::eq(schema,"chrono-github-ci/v4") && facts.is_some() { Ok(()) }
    else { Err("unsupported CI provider/schema") }
}

pub(crate) fn workflow_host_ownership(full: bool, profile: &str, context: &str)
    -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (
        cache_action::path_part(context.spec_bytes(),0,".chrono-harness/".spec_bytes()) &&
        if full {
            cache_action::path_part(profile.spec_bytes(),0,".chrono-harness/".spec_bytes()) &&
            !cache_action::path_part(profile.spec_bytes(),0,".chrono-harness/state/".spec_bytes())
        } else { cache_action::path_part(profile.spec_bytes(),0,".chrono-harness/ci/".spec_bytes()) }),
        out is Err ==> out == Err::<(),&str>("CI host configuration/context ownership invalid"),
{
    if policy_owned(full, path_starts(profile,".chrono-harness/"),
        path_starts(profile,".chrono-harness/state/"), path_starts(profile,".chrono-harness/ci/"),
        path_starts(context,".chrono-harness/")) { Ok(()) }
    else { Err("CI host configuration/context ownership invalid") }
}

pub(crate) fn workflow_context_path(context: &str, artifacts: &str) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == cache_action::path_part(context.spec_bytes(),0,artifacts.spec_bytes()),
        out is Err ==> out == Err::<(),&str>("context must reside in artifact directory"),
{
    if path_starts(context,artifacts) { Ok(()) }
    else { Err("context must reside in artifact directory") }
}

pub(crate) fn facts_ownership(
    path: &str, artifact: &str, context: &str, runner: &str, generator: &str, inventory: Option<&str>,
) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (
        cache_action::path_part(path.spec_bytes(),0,".chrono-harness/".spec_bytes()) &&
        !cache_action::path_part(path.spec_bytes(),0,artifact.spec_bytes()) &&
        !path_overlap_spec(path,context) && !path_overlap_spec(path,runner) &&
        !path_overlap_spec(path,generator) && (inventory is None || !path_overlap_spec(path,inventory.unwrap()))),
        out is Err ==> out == Err::<(), &str>("facts_config must name a separate host policy input"),
{
    if !cache_action::has_part(path.as_bytes(),0,".chrono-harness/".as_bytes())
        || cache_action::has_part(path.as_bytes(),0,artifact.as_bytes())
        || overlap(path,context) || overlap(path,runner) || overlap(path,generator)
        || match inventory { Some(p) => overlap(path,p), None => false }
    {
        Err("facts_config must name a separate host policy input")
    } else { Ok(()) }
}

pub(crate) open spec fn path_overlap_spec(a: &str, b: &str) -> bool {
    path_overlap_bytes(a.spec_bytes(),b.spec_bytes())
}

pub(crate) open spec fn path_overlap_bytes(a:Seq<u8>,b:Seq<u8>) -> bool {
    a == b ||
    (a.len() < b.len() && b[a.len() as int] == 47 &&
     cache_action::path_part(b,0,a)) ||
    (b.len() < a.len() && a[b.len() as int] == 47 &&
     cache_action::path_part(a,0,b))
}


fn under(path:&[u8], parent:&[u8]) -> (inside:bool)
    ensures inside == (parent.len() < path.len() && path@[parent.len() as int] == 47 &&
        cache_action::path_part(path@,0,parent@)),
{
    parent.len() < path.len() && path[parent.len()] == 47 && cache_action::has_part(path,0,parent)
}

pub(crate) open spec fn quoted_bytes(input: Seq<u8>, count: nat) -> Seq<u8>
    recommends count <= input.len()
    decreases count,
{
    if count == 0 { seq![39u8] }
    else {
        let prior = quoted_bytes(input,(count-1) as nat);
        if input[count-1] == 39 { prior + seq![39u8,34u8,39u8,34u8,39u8] }
        else { prior.push(input[count-1]) }
    }
}

pub(crate) fn shell_bytes(input: &[u8]) -> (out: Vec<u8>)
    ensures out@ == quoted_bytes(input@,input.len() as nat).push(39u8),
{
    let mut out = vec![39u8];
    let mut i = 0usize;
    while i < input.len()
        invariant i <= input.len(), out@ == quoted_bytes(input@,i as nat),
        decreases input.len()-i,
    {
        let byte = input[i];
        if byte == b'\'' {
            out.extend_from_slice(&[b'\'',b'"',b'\'',b'"',b'\'']);
        } else {
            out.push(byte);
        }
        i += 1;
    }
    out.push(b'\'');
    out
}

fn overlap(a:&str,b:&str) -> (shared:bool)
    ensures shared == path_overlap_spec(a,b),
{
    incremental_receipts::equal_bytes(a.as_bytes(),b.as_bytes())
        || under(a.as_bytes(),b.as_bytes()) || under(b.as_bytes(),a.as_bytes())
}

pub(crate) open spec fn inventory_separate(path: &str, artifact: &str, inputs: Seq<&str>, judges: Seq<initial::Binding>) -> bool {
    cache_action::path_part(path.spec_bytes(), 0, ".chrono-harness/ci/".spec_bytes())
        && !cache_action::path_part(path.spec_bytes(), 0, artifact.spec_bytes())
        && (forall|i:int| 0 <= i < inputs.len() ==> !path_overlap_spec(path, #[trigger] inputs[i]))
        && (forall|i:int| 0 <= i < judges.len() ==> !path_overlap_bytes(path.spec_bytes(),vstd::utf8::encode_utf8((#[trigger] judges[i]).executable@)))
}

pub(crate) fn inventory_ownership(
    path: &str, artifact: &str, inputs: &[&str], judges: &[initial::Binding],
) -> (out:Result<(), &'static str>)
    ensures out.is_ok() == inventory_separate(path,artifact,inputs@,judges@),
        out is Err ==> out->Err_0@ == "initial inventory output must have separate CI-owned path"@,
{
    let error = "initial inventory output must have separate CI-owned path";
    if !path_starts(path, ".chrono-harness/ci/") || path_starts(path, artifact) { return Err(error); }
    let mut i = 0;
    while i < inputs.len()
        invariant i <= inputs.len(),
            error@ == "initial inventory output must have separate CI-owned path"@,
            forall|j:int| 0 <= j < i ==> !path_overlap_spec(path, #[trigger] inputs@[j]),
        decreases inputs.len() - i,
    {
        let collided = overlap(path, inputs[i]);
        assert(collided == path_overlap_spec(path,inputs@[i as int]));
        if collided { return Err(error); }
        i += 1;
    }
    let mut j = 0;
    while j < judges.len()
        invariant j <= judges.len(),
            error@ == "initial inventory output must have separate CI-owned path"@,
            forall|k:int| 0 <= k < j ==> !path_overlap_bytes(path.spec_bytes(),vstd::utf8::encode_utf8((#[trigger] judges@[k]).executable@)),
        decreases judges.len() - j,
    {
        let executable = judges[j].executable.as_str();
        let collided = overlap(path, executable);
        assert(collided == path_overlap_bytes(path.spec_bytes(),vstd::utf8::encode_utf8(judges@[j as int].executable@)));
        if collided { return Err(error); }
        j += 1;
    }
    Ok(())
}

pub(crate) open spec fn allowed_bootstrap_byte(b: u8) -> bool { b != 0 && b != 10 && b != 13 }

fn clean_bootstrap(text: &str) -> (ok:bool)
    ensures ok == (forall|i:int| 0 <= i < text.spec_bytes().len() ==> allowed_bootstrap_byte(#[trigger] text.spec_bytes()[i])),
{
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes@ == text.spec_bytes(),
            forall|j:int| 0 <= j < i ==> allowed_bootstrap_byte(#[trigger] bytes@[j]),
        decreases bytes.len() - i,
    {
        if matches!(bytes[i], 0 | 10 | 13) { return false; }
        i += 1;
    }
    true
}

pub(crate) fn workflow_settings(
    name: &str, runner: &str, push: usize, pull: usize, timeout: u32, bootstrap: &[String],
) -> (out:Result<(), &'static str>)
    ensures out.is_ok() == (name@.len()>0 && runner@.len()>0 && push>0 && pull>0 && timeout>0
        && bootstrap.len()>0 && forall|i:int,j:int| 0 <= i < bootstrap.len()
            && 0 <= j < vstd::utf8::encode_utf8(bootstrap@[i]@).len()
            ==> allowed_bootstrap_byte(#[trigger] vstd::utf8::encode_utf8(bootstrap@[i]@)[j])),
        out is Err ==> out->Err_0@ == "missing/invalid CI settings"@,
{
    let error = "missing/invalid CI settings";
    if name.is_empty() || runner.is_empty() || push == 0 || pull == 0 || timeout == 0 || bootstrap.is_empty() {
        return Err(error);
    }
    let mut i = 0;
    while i < bootstrap.len()
        invariant i <= bootstrap.len(),
            error@ == "missing/invalid CI settings"@,
            forall|k:int,j:int| 0 <= k < i && 0 <= j < vstd::utf8::encode_utf8(bootstrap@[k]@).len()
                ==> allowed_bootstrap_byte(#[trigger] vstd::utf8::encode_utf8(bootstrap@[k]@)[j]),
        decreases bootstrap.len()-i,
    {
        let text=bootstrap[i].as_str();
        let clean=clean_bootstrap(text);
        assert(text.spec_bytes()==vstd::utf8::encode_utf8(bootstrap@[i as int]@));
        if !clean { return Err(error); }
        i += 1;
    }
    Ok(())
}

pub(crate) open spec fn unicode_control(ch: char) -> bool {
    (ch as int) < 32 || 127 <= (ch as int) <= 159
}

pub(crate) fn is_unicode_control(ch: char) -> (control:bool)
    ensures control == unicode_control(ch),
{
    (ch as u32) < 32 || 127 <= (ch as u32) && (ch as u32) <= 159
}

pub(crate) open spec fn literal_branch_character(ch: char) -> bool {
    !(unicode_control(ch)
      || ch == '*' || ch == '?' || ch == '[' || ch == ']' || ch == '+' || ch == '\\' || ch == ':')
}

pub(crate) fn literal_event_branch(name: &str) -> (ok:bool)
    ensures ok == (name@.len()>0 && name@[0] != '!' &&
        forall|i:int| 0 <= i < name@.len() ==> literal_branch_character(#[trigger] name@[i])),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = name.chars();
    let mut first = true;
    let ghost mut i = 0int;
    loop
        invariant
            0 <= i <= name@.len(), chars.remaining() == name@.skip(i),
            first == (i == 0),
            i>0 ==> name@[0] != '!',
            forall|j:int| 0 <= j < i ==> literal_branch_character(#[trigger] name@[j]),
        decreases name@.len()-i,
    {
        let Some(ch) = chars.next() else { return !name.is_empty(); };
        proof { assert(ch == name@[i]); name@.lemma_seq_skip_skip(i); }
        if first && ch=='!' { return false; }
        first = false;
        if matches!(ch, '*'|'?'|'['|']'|'+'|'\\'|':') || is_unicode_control(ch) {
            return false;
        }
        proof { i=i+1; }
    }
}

pub(crate) open spec fn baseline_ref_byte(b:u8, prefix:bool, cr:bool) -> bool {
    !(b==32 || b==10 || b==0 || (cr && b==13) ||
      (prefix && (b==42 || b==63 || b==91 || b==92)))
}

fn baseline_ref_clean(text:&str, prefix:bool, cr:bool) -> (ok:bool)
    ensures ok == (forall|i:int| 0 <= i < text.spec_bytes().len() ==> baseline_ref_byte(#[trigger] text.spec_bytes()[i],prefix,cr)),
{
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes@ == text.spec_bytes(),
            forall|j:int| 0 <= j < i ==> baseline_ref_byte(#[trigger] bytes@[j],prefix,cr),
        decreases bytes.len()-i,
    {
        let b = bytes[i];
        if matches!(b, 32|10|0) || cr && b==13 || prefix && matches!(b,42|63|91|92) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn creation_baseline_allowed(reference: &str) -> (ok:bool)
    ensures ok == ((reference@ == ":default"@ ||
        cache_action::path_part(reference.spec_bytes(),0,"refs/heads/".spec_bytes())) &&
        (forall|i:int| 0 <= i < reference.spec_bytes().len() ==> baseline_ref_byte(#[trigger] reference.spec_bytes()[i],false,false))),
{
    (str::eq(reference,":default") || path_starts(reference,"refs/heads/"))
        && baseline_ref_clean(reference,false,false)
}

pub(crate) open spec fn ascii_fold(byte:u8) -> u8 {
    if 65 <= byte <= 90 { (byte+32) as u8 } else { byte }
}

pub(crate) fn fold_ascii_byte(byte:u8) -> (folded:u8)
    ensures folded == ascii_fold(byte),
{
    if 65 <= byte && byte <= 90 { byte+32 } else { byte }
}

pub(crate) open spec fn integration_prefix(text:&str) -> bool {
    &&& text.spec_bytes().len() >= "refs/heads/integration/".spec_bytes().len()
    &&& forall|i:int| 0 <= i < "refs/heads/integration/".spec_bytes().len() ==>
        ascii_fold(#[trigger] text.spec_bytes()[i]) == "refs/heads/integration/".spec_bytes()[i]
}

fn integration_baseline_prefix(text:&str) -> (found:bool)
    ensures found == integration_prefix(text),
{
    let prefix = "refs/heads/integration/".as_bytes();
    let bytes = text.as_bytes();
    if bytes.len() < prefix.len() { return false; }
    let mut i = 0;
    while i < prefix.len()
        invariant
            prefix@ == "refs/heads/integration/".spec_bytes(), bytes@ == text.spec_bytes(),
            i <= prefix.len() <= bytes.len(),
            forall|j:int| 0 <= j < i ==> ascii_fold(#[trigger] bytes@[j]) == prefix@[j],
        decreases prefix.len()-i,
    {
        let folded = fold_ascii_byte(bytes[i]);
        if folded != prefix[i] { return false; }
        i += 1;
    }
    true
}

pub(crate) open spec fn valid_baseline(prefix: &str, base: &str) -> bool {
    &&& cache_action::path_part(prefix.spec_bytes(),0,"refs/heads/".spec_bytes())
    &&& prefix.spec_bytes().len() > "refs/heads/".spec_bytes().len()
    &&& cache_action::path_part(prefix.spec_bytes(),prefix.spec_bytes().len()-"/".spec_bytes().len(),"/".spec_bytes())
    &&& (forall|i:int| 0 <= i < prefix.spec_bytes().len() ==> baseline_ref_byte(#[trigger] prefix.spec_bytes()[i],true,true))
    &&& cache_action::path_part(base.spec_bytes(),0,"refs/heads/".spec_bytes())
    &&& (forall|i:int| 0 <= i < base.spec_bytes().len() ==> baseline_ref_byte(#[trigger] base.spec_bytes()[i],false,true))
    &&& !cache_action::path_part(base.spec_bytes(),0,prefix.spec_bytes())
}

pub(crate) open spec fn prefix_conflict(prefix:&str, previous:Seq<PushBaseline>) -> bool {
    exists|i:int| 0 <= i < previous.len() &&
        (cache_action::path_part(prefix.spec_bytes(),0,vstd::utf8::encode_utf8((#[trigger] previous[i]).ref_prefix@)) ||
         cache_action::path_part(vstd::utf8::encode_utf8(previous[i].ref_prefix@),0,prefix.spec_bytes()))
}

pub(crate) fn check_baseline(target: bool, prefix: &str, base: &str, previous: &[PushBaseline]) -> (out:Result<(), &'static str>)
    ensures out == if target && integration_prefix(prefix) {
        Err("integration/** targets cannot use a development push baseline")
    } else if !valid_baseline(prefix,base) {
        Err("invalid push baseline: literal branch prefix and separate baseline ref required")
    } else if prefix_conflict(prefix,previous@) {
        Err("ambiguous overlapping push baseline prefixes")
    } else { Ok(()) },
{
    if target && integration_baseline_prefix(prefix) {
        return Err("integration/** targets cannot use a development push baseline");
    }
    if !path_starts(prefix,"refs/heads/") || !path_ends(prefix,"/") ||
        prefix.as_bytes().len() <= "refs/heads/".as_bytes().len() || !baseline_ref_clean(prefix,true,true) ||
        !path_starts(base,"refs/heads/") || !baseline_ref_clean(base,false,true) || path_starts(base,prefix)
    {
        return Err("invalid push baseline: literal branch prefix and separate baseline ref required");
    }
    assert(valid_baseline(prefix,base));
    let mut i = 0;
    while i < previous.len()
        invariant i <= previous.len(), valid_baseline(prefix,base), !(target && integration_prefix(prefix)),
          forall|j:int| 0 <= j < i ==>
            !cache_action::path_part(prefix.spec_bytes(),0,vstd::utf8::encode_utf8((#[trigger] previous@[j]).ref_prefix@)) &&
            !cache_action::path_part(vstd::utf8::encode_utf8(previous@[j].ref_prefix@),0,prefix.spec_bytes()),
        decreases previous.len()-i,
    {
        let prior = previous[i].ref_prefix.as_str();
        let conflict = path_starts(prefix,prior) || path_starts(prior,prefix);
        assert(prior.spec_bytes()==vstd::utf8::encode_utf8(previous@[i as int].ref_prefix@));
        if conflict {
            assert(prefix_conflict(prefix,previous@));
            return Err("ambiguous overlapping push baseline prefixes");
        }
        i += 1;
    }
    assert(!prefix_conflict(prefix,previous@));
    Ok(())
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct PushBaseline {
    pub ref_prefix: String,
    pub base_ref: String,
}

pub(crate) open spec fn creation_id(b:Seq<u8>) -> bool {
    (b.len() == 40 || b.len() == 64) && forall|i:int| 0 <= i < b.len() ==> b[i] == 48
}

/// None denotes malformed input. The two push paths accept both object widths.
pub(crate) fn push_creation(before:&str) -> (created:Option<bool>)
    ensures created == if creation_id(before.spec_bytes()) { Some(true) }
        else if object_id(before.spec_bytes()) { Some(false) } else { None },
{
    let bytes = before.as_bytes();
    if bytes.len() != 40 && bytes.len() != 64 { return None; }
    match hex_content(bytes) {
        Some(nonzero) => Some(!nonzero),
        None => {
            assert(!creation_id(bytes@)) by {
                if creation_id(bytes@) {
                    assert forall|i:int| 0 <= i < bytes.len() implies hex_digit(#[trigger] bytes@[i]) by {};
                }
            }
            None
        },
    }
}

pub(crate) fn creation_reference(configured:&str, default:Option<&str>) -> (out:Result<String,String>)
    ensures if configured@ != ":default"@ { out matches Ok(r) && r@ == configured@ }
        else if default matches Some(name) && name@.len() > 0 {
            out matches Ok(r) && r@ == "refs/heads/"@ + default.unwrap()@
        } else { out matches Err(e) && e@ == "branch creation requires the event repository.default_branch"@ },
{
    if configured != ":default" { return Ok(configured.to_owned()); }
    if let Some(name) = default {
        if !name.is_empty() { return Ok(String::from_str("refs/heads/").concat(name)); }
    }
    Err("branch creation requires the event repository.default_branch".to_owned())
}

pub(crate) open spec fn applies(rule:PushBaseline, reference:&str) -> bool {
    cache_action::path_part(reference.spec_bytes(),0,vstd::utf8::encode_utf8(rule.ref_prefix@))
}

pub(crate) open spec fn first_baseline(rules:&[PushBaseline], reference:&str, base:Option<&str>) -> bool {
    match base {
        None => forall|i:int| 0 <= i < rules.len() ==> !applies(#[trigger] rules@[i],reference),
        Some(r) => exists|i:int| 0 <= i < rules.len() && applies(#[trigger] rules@[i],reference)
            && r@ == rules@[i].base_ref@ && forall|j:int| 0 <= j < i ==> !applies(#[trigger] rules@[j],reference),
    }
}

pub(crate) fn configured_baseline<'a>(rules:&'a [PushBaseline], reference:&str) -> (base:Option<&'a str>)
    ensures first_baseline(rules,reference,base),
{
    let mut i = 0;
    while i < rules.len()
        invariant i <= rules.len(), forall|j:int| 0 <= j < i ==> !applies(#[trigger] rules@[j],reference),
        decreases rules.len()-i,
    {
        let rule = &rules[i];
        if cache_action::has_part(reference.as_bytes(),0,rule.ref_prefix.as_str().as_bytes()) {
            return Some(rule.base_ref.as_str());
        }
        i += 1;
    }
    None
}

pub(crate) enum PushBase<'a> { Before, Creation(&'a str), Configured(&'a str) }

/// Validate the event ref before selecting a configured baseline, even on creation.
pub(crate) fn push_base<'a,F:FnOnce(&'a str)->Result<(),String>>(
    before:&str, declared:bool, reference:Option<&'a str>, rules:&'a [PushBaseline], check:F,
) -> (out:Result<PushBase<'a>,String>)
    requires reference is Some ==> check.requires((reference.unwrap(),)),
    ensures ({
        let creation = creation_id(before.spec_bytes());
        if creation && !declared { out matches Err(e) && e@ == "zero before without branch-creation event"@ }
        else if !creation && !object_id(before.spec_bytes()) { out matches Err(e) && e@ == "invalid full OID: "@ + before@ }
        else if !creation && rules.len() == 0 { out matches Ok(PushBase::Before) }
        else if reference is None || !cache_action::path_part(reference.unwrap().spec_bytes(),0,"refs/heads/".spec_bytes()) {
            out matches Err(e) && e@ == if creation { "branch-creation event requires refs/heads/... ref"@ }
                else { "configured push baseline requires refs/heads/... ref"@ }
        } else {
            let r = reference.unwrap();
            match out {
                Err(e) => check.ensures((r,),Err(e)),
                Ok(choice) => check.ensures((r,),Ok(())) && match choice {
                    PushBase::Configured(b) => first_baseline(rules,r,Some(b)),
                    PushBase::Creation(event) => creation && event@ == r@ && first_baseline(rules,r,None),
                    PushBase::Before => !creation && first_baseline(rules,r,None),
                },
            }
        }
    }),
{
    let creation = match push_creation(before) {
        None => return Err(String::from_str("invalid full OID: ").concat(before)),
        Some(flag) => flag,
    };
    if creation && !declared { return Err("zero before without branch-creation event".to_owned()); }
    if !creation && rules.is_empty() { return Ok(PushBase::Before); }
    if let Some(r) = reference {
        if cache_action::has_part(r.as_bytes(),0,"refs/heads/".as_bytes()) {
            check(r)?;
            if let Some(base) = configured_baseline(rules,r) { return Ok(PushBase::Configured(base)); }
            return Ok(if creation { PushBase::Creation(r) } else { PushBase::Before });
        }
    }
    Err(if creation { "branch-creation event requires refs/heads/... ref" }
        else { "configured push baseline requires refs/heads/... ref" }.to_owned())
}

pub fn initial_branch<E,F:FnOnce()->Result<bool,E>>(same_ref:bool,standalone:bool,root:F)
    -> (initial:Result<bool,E>)
    requires !same_ref && standalone ==> root.requires(()),
    ensures same_ref ==> initial == Ok::<bool,E>(true),
        !same_ref && !standalone ==> initial == Ok::<bool,E>(false),
        !same_ref && standalone ==> root.ensures((),initial),
{
    if same_ref { Ok(true) } else if standalone { root() } else { Ok(false) }
}

pub fn manual_base(initial:bool,empty:bool) -> (out:Result<bool,&'static str>)
    ensures out.is_err() == (initial && !empty),
        out.is_ok() ==> out.unwrap() == !empty,
{
    if initial && !empty { Err("manual initial cannot include base") } else { Ok(!empty) }
}

pub fn policy_owned(full:bool, host:bool, state:bool, ci:bool, context:bool) -> (ok:bool)
    ensures ok == (context && if full { host && !state } else { ci }),
{ context && if full { host && !state } else { ci } }

/// Only PR target registration opts into integration checks. A push-only
/// development prefix may continue using a standalone comparison.
fn integration_target(push:&[String], pull:&[String]) -> (out:Result<bool,&'static str>)
    ensures ({
        let target = exists|i:int| 0 <= i < pull.len() && #[trigger] pull@[i]@ == "integration/**"@;
        let landing = exists|i:int| 0 <= i < push.len() && #[trigger] push@[i]@ == "integration/**"@;
        out.is_err() == (target && !landing) && (out.is_ok() ==> out.unwrap() == target)
    }),
{
    if !allocation::names_batch(pull,"integration/**") { return Ok(false); }
    if !allocation::names_batch(push,"integration/**") {
        return Err("integration/** PR targets require an integration/** push filter");
    }
    Ok(true)
}

// A literal mismatch before the first pattern operator proves separation.
// Leave actual glob matching to GitHub. '?' can make its preceding literal optional.
spec fn may_cover(p:Seq<u8>, prefix:Seq<u8>, i:int) -> bool
    decreases prefix.len() - i,
{
    i >= prefix.len() || (0 <= i < p.len() && (
        p[i] == 42 || p[i] == 63 || p[i] == 91 || p[i] == 43 || p[i] == 92
        || (i+1 < p.len() && p[i+1] == 63)
        || (p[i] == prefix[i] && may_cover(p,prefix,i+1))))
}

fn filter_overlap(p:&[u8], prefix:&[u8], i:usize) -> (overlap:bool)
    ensures overlap == may_cover(p@,prefix@,i as int),
    decreases prefix.len() - i,
{
    if i >= prefix.len() { return true; }
    if i >= p.len() { return false; }
    p[i] == b'*' || p[i] == b'?' || p[i] == b'[' || p[i] == b'+' || p[i] == b'\\'
        || (i + 1 < p.len() && p[i+1] == b'?')
        || (p[i] == prefix[i] && filter_overlap(p,prefix,i+1))
}

fn target_filter(push:bool, negative:bool, pattern:&str) -> (ok:bool)
    ensures ok == (pattern@ != "integration/"@ && if negative {
        !may_cover(pattern.spec_bytes(),"integration/".spec_bytes(),0)
    } else { push || !may_cover(pattern.spec_bytes(),"feature/".spec_bytes(),0) }),
{
    pattern != "integration/" && if negative {
        !filter_overlap(pattern.as_bytes(),"integration/".as_bytes(),0)
    } else { push || !filter_overlap(pattern.as_bytes(),"feature/".as_bytes(),0) }
}

pub fn inventory_match(adopting:bool, equal:bool) -> (same:Result<bool,()>)
    ensures same.is_err() == (adopting && !equal), same.is_ok() ==> same.unwrap() == equal,
{
    if adopting && !equal { Err(()) } else { Ok(equal) }
}


#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct InitialInventory {
    pub path: String,
    pub profile: initial::Profile,
}

pub(crate) fn inventory_bytes<'a,F: FnOnce(&'a initial::Profile)->Result<Vec<u8>,String>>(
    selected: Option<&'a InitialInventory>, encode:F,
) -> (out:Result<Option<(&'a str,Vec<u8>)>,String>)
    requires selected is Some ==> encode.requires((&selected.unwrap().profile,)),
    ensures match selected {
        None => out == Ok::<Option<(&str,Vec<u8>)>,String>(None),
        Some(item) => match out {
            Err(e) => encode.ensures((&item.profile,),Err(e)),
            Ok(None) => false,
            Ok(Some((path,bytes))) => path@ == item.path@ &&
                exists|raw: Vec<u8>| #[trigger] encode.ensures((&item.profile,),Ok(raw))
                    && bytes@ == raw@.push(10u8),
        },
    },
{
    let item = match selected { Some(item) => item, None => return Ok(None) };
    let mut bytes = encode(&item.profile)?;
    assert(encode.ensures((&item.profile,),Ok(bytes)));
    bytes.push(b'\n');
    Ok(Some((item.path.as_str(),bytes)))
}

pub(crate) enum InventoryUse { Generate, Init { existing: bool } }

pub(crate) open spec fn inventory_observed(path:&str, expected:Seq<u8>, usage:InventoryUse,
    observed:Result<Option<Vec<u8>>,String>, out:Result<bool,String>) -> bool {
    match observed {
        Err(e) => out == Err::<bool,String>(e),
        Ok(None) => out == Ok::<bool,String>(false),
        Ok(Some(bytes)) => if (usage matches InventoryUse::Init { existing:false }) && bytes@ != expected {
            out matches Err(e) && e@ == "initial inventory adoption collision: "@ + path@
        } else { out == Ok::<bool,String>(bytes@ == expected) },
    }
}

pub(crate) fn inventory_status<'a,F:FnOnce(&'a str)->Result<Option<Vec<u8>>,String>>(
    initial:Option<&(&'a str,Vec<u8>)>, usage:InventoryUse, read:F,
) -> (out:Result<bool,String>)
    requires initial is Some ==> read.requires((initial.unwrap().0,)),
    ensures match initial {
        None => out == Ok::<bool,String>(true),
        Some(item) => exists|observed:Result<Option<Vec<u8>>,String>|
            #[trigger] read.ensures((item.0,),observed)
            && inventory_observed(item.0,item.1@,usage,observed,out),
    },
{
    let item = match initial { Some(item) => item, None => return Ok(true) };
    let path = item.0;
    let observed = read(path);
    assert(read.ensures((path,),observed));
    let bytes = match observed {
        Err(e) => return Err(e),
        Ok(None) => return Ok(false),
        Ok(Some(bytes)) => bytes,
    };
    let adopting = match usage { InventoryUse::Generate => false, InventoryUse::Init { existing } => !existing };
    match inventory_match(adopting,incremental_receipts::equal_bytes(&item.1,&bytes)) {
        Ok(same) => Ok(same),
        Err(()) => Err(String::from_str("initial inventory adoption collision: ").concat(path)),
    }
}

pub fn cli_option(name:&str, fresh:bool) -> (allowed:bool)
    ensures allowed == (fresh && (name@ == "--host-root"@ || name@ == "--config"@
        || name@ == "--from"@ || name@ == "--previous-config"@)),
{
    fresh && (str::eq(name,"--host-root") || str::eq(name,"--config")
        || str::eq(name,"--from") || str::eq(name,"--previous-config"))
}

pub(crate) fn previous_projection<'a>(input: &'a str, declared: Option<&'a str>) -> (out: &'a str)
    ensures out == match declared { Some(path) => path, None => input },
{
    declared.unwrap_or(input)
}

pub fn version_line(version: &str) -> (line: String)
    ensures line@ == "chrono-ci "@ + version@,
{
    String::from_str("chrono-ci ").concat(version)
}

pub fn workflow_size_allowed(path: &str, bytes: usize) -> (allowed: bool)
    ensures allowed == (bytes <= 500_000 ||
        !cache_action::path_part(path.spec_bytes(), 0, ".github/workflows/".spec_bytes())),
{
    bytes <= 500_000 || !cache_action::has_part(path.as_bytes(), 0, ".github/workflows/".as_bytes())
}

pub enum OutputError { InvalidUtf8, Collision }

// The adapter distinguishes a missing file from all other I/O failures and decodes UTF-8.
pub fn loaded_output(current: Result<Option<&str>, ()>, expected: &str, marker: &str)
    -> (matched: Result<bool, OutputError>)
    ensures match current {
        Err(()) => matched matches Err(OutputError::InvalidUtf8),
        Ok(None) => matched == Ok::<bool, OutputError>(false),
        Ok(Some(text)) => {
            if cache_action::path_part(text.spec_bytes(), 0, marker.spec_bytes()) {
                matched == Ok::<bool, OutputError>(text.spec_bytes() == expected.spec_bytes())
            } else {
                matched matches Err(OutputError::Collision)
            }
        },
    },
{
    match current {
        Err(()) => Err(OutputError::InvalidUtf8),
        Ok(None) => Ok(false),
        Ok(Some(text)) => {
            if !cache_action::has_part(text.as_bytes(), 0, marker.as_bytes()) {
                return Err(OutputError::Collision);
            }
            Ok(observed_field_equal(Some(text.as_bytes()), Some(expected.as_bytes())))
        },
    }
}

// Missing is distinct from failed I/O and from a file that could not be decoded.
pub(crate) type OutputRead = Result<Result<Option<String>, ()>, String>;

pub(crate) open spec fn output_observed(path:&str, expected:&str, marker:&str,
    observed:OutputRead, out:Result<bool,String>) -> bool {
    match observed {
        Err(e) => out == Err::<bool,String>(e),
        Ok(Err(())) => out matches Err(e) && e@ == "owned output is not UTF-8"@,
        Ok(Ok(None)) => out == Ok::<bool,String>(false),
        Ok(Ok(Some(text))) =>
            if cache_action::path_part(vstd::utf8::encode_utf8(text@),0,marker.spec_bytes()) {
                out == Ok::<bool,String>(vstd::utf8::encode_utf8(text@) == expected.spec_bytes())
            } else { out matches Err(e) && e@ == "unowned workflow collision: "@ + path@ },
    }
}

/// Apply the byte limit before reading the destination, even on collision.
pub(crate) fn check_output<'a,R:FnOnce(&'a str)->OutputRead,L:FnOnce(&'a str,usize)->String>(
    path:&'a str, expected:&str, marker:&str, read:R, limit_error:L,
) -> (out:Result<bool,String>)
    requires (expected.spec_bytes().len() <= 500_000 ||
        !cache_action::path_part(path.spec_bytes(),0,".github/workflows/".spec_bytes()))
        ==> read.requires((path,)),
        forall|size:usize| size == expected.spec_bytes().len() && size > 500_000
            && cache_action::path_part(path.spec_bytes(),0,".github/workflows/".spec_bytes())
            ==> #[trigger] limit_error.requires((path,size)),
    ensures if expected.spec_bytes().len() > 500_000 &&
        cache_action::path_part(path.spec_bytes(),0,".github/workflows/".spec_bytes()) {
        out is Err && limit_error.ensures((path,expected.spec_bytes().len() as usize),out->Err_0)
    } else {
        exists|seen:OutputRead| #[trigger] read.ensures((path,),seen)
            && output_observed(path,expected,marker,seen,out)
    },
{
    let size = expected.as_bytes().len();
    assert(size == expected.spec_bytes().len());
    if !workflow_size_allowed(path,size) {
        let message = limit_error(path,size);
        assert(limit_error.ensures((path,size),message));
        return Err(message);
    }
    let seen = read(path);
    assert(read.ensures((path,),seen));
    let contents = match seen {
        Err(e) => {
            assert(read.ensures((path,),Err(e)));
            assert(output_observed(path,expected,marker,seen,Err(e)));
            return Err(e);
        },
        Ok(value) => value,
    };
    let current = match &contents {
        Err(()) => Err(()),
        Ok(None) => Ok(None),
        Ok(Some(text)) => Ok(Some(text.as_str())),
    };
    let result = match loaded_output(current,expected,marker) {
        Ok(same) => Ok(same),
        Err(OutputError::InvalidUtf8) => Err("owned output is not UTF-8".to_owned()),
        Err(OutputError::Collision) => Err(String::from_str("unowned workflow collision: ").concat(path)),
    };
    assert(output_observed(path,expected,marker,seen,result));
    result
}

pub enum OutputChange { Keep, Drift, Write }

pub fn output_change(matches: bool, verify: bool) -> (change: OutputChange)
    ensures match change {
        OutputChange::Keep => matches,
        OutputChange::Drift => !matches && verify,
        OutputChange::Write => !matches && !verify,
    },
{
    if matches { OutputChange::Keep }
    else if verify { OutputChange::Drift }
    else { OutputChange::Write }
}

/// The second input is read only after the first succeeds, even when the
/// first observation is a mismatch. Keep both observations for publication.
pub(crate) fn generation_inputs<T,U,F:FnOnce(&T)->Result<U,String>>(
    first:Result<T,String>, next:F,
) -> (out:Result<(T,U),String>)
    requires first is Ok ==> next.requires((&first.unwrap(),)),
    ensures match first {
        Err(e) => out == Err::<(T,U),String>(e),
        Ok(a) => match out {
            Err(e) => next.ensures((&a,),Err(e)),
            Ok((b,c)) => b == a && next.ensures((&a,),Ok(c)),
        },
    },
{
    let a = first?;
    let b = next(&a)?;
    Ok((a,b))
}

/// Complete the original staged write before syncing and publishing.
pub(crate) fn staged_output<S,W,F,R>(
    state: S, bytes: &[u8], write: W, sync: F, publish: R,
) -> (out: Result<(),String>)
    where W: FnOnce(&S,&[u8]) -> Result<(),String>, F: FnOnce(&S) -> Result<(),String>,
        R: FnOnce() -> Result<(),String>,
    requires write.requires((&state,bytes)),
        write.ensures((&state,bytes),Ok(())) ==> sync.requires((&state,)),
        write.ensures((&state,bytes),Ok(())) && sync.ensures((&state,),Ok(())) ==> publish.requires(()),
    ensures
        (out is Err && write.ensures((&state,bytes),out))
        || (write.ensures((&state,bytes),Ok(())) &&
            (out is Err && sync.ensures((&state,),out)
                || sync.ensures((&state,),Ok(())) && publish.ensures((),out))),
{
    let written = write(&state,bytes);
    assert(write.ensures((&state,bytes),written));
    written?;
    let synced = sync(&state);
    assert(sync.ensures((&state,),synced));
    synced?;
    publish()
}

/// Finish adoption only after all observations have been checked.
pub(crate) fn initialize_output<C,W>(
    inventory: Option<(&str,&[u8])>, adopt: bool, workflow: (&str,&[u8],bool), config: C, write: W,
) -> (out: Result<bool,String>)
    where C: FnOnce() -> Result<(),String>, W: Fn(&str,&[u8]) -> Result<(),String>,
    requires
        inventory is Some ==> write.requires(inventory.unwrap()),
        adopt ==> config.requires(()),
        !workflow.2 ==> write.requires((workflow.0,workflow.1)),
    ensures {
        let ready = inventory is None || write.ensures(inventory.unwrap(),Ok(()));
        let configured = !adopt || config.ensures((),Ok(()));
        match out {
            Ok(changed) => ready && configured && (workflow.2 || write.ensures((workflow.0,workflow.1),Ok(())))
                && changed == (inventory is Some || adopt || !workflow.2),
            Err(e) => (inventory is Some && write.ensures(inventory.unwrap(),Err(e)))
                || (ready && ((adopt && config.ensures((),Err(e)))
                    || configured && !workflow.2 && write.ensures((workflow.0,workflow.1),Err(e)))),
        }
    },
{
    if let Some((path,bytes)) = inventory {
        let result = write(path,bytes);
        assert(write.ensures((path,bytes),result));
        result?;
    }
    if adopt {
        let result = config();
        assert(config.ensures((),result));
        result?;
    }
    let (path,bytes,same) = workflow;
    if !same {
        let result = write(path,bytes);
        assert(write.ensures((path,bytes),result));
        result?;
    }
    Ok(inventory.is_some() || adopt || !same)
}

/// Only Check may have a second destination. Both files have been preflighted.
pub(crate) enum Generation<'a> {
    Check(Option<(&'a str,&'a [u8],bool)>),
    Release,
    Full,
}

pub(crate) open spec fn pending_inventory<'a>(source:Generation<'a>) -> Option<(&'a str,&'a [u8])> {
    match source {
        Generation::Check(Some((path,data,false))) => Some((path,data)),
        _ => None,
    }
}

/// Verification diagnoses the workflow first. Publication commits the inventory first.
pub(crate) fn publish_generation<W:Fn(&str,&[u8])->Result<(),String>>(
    source:Generation, verify:bool, path:&str, data:&[u8], same:bool, write:W,
) -> (out:Result<bool,String>)
    requires
        !verify && pending_inventory(source) is Some ==> write.requires(pending_inventory(source).unwrap()),
        !verify && !same && (pending_inventory(source) is None
            || write.ensures(pending_inventory(source).unwrap(),Ok(()))) ==> write.requires((path,data)),
    ensures ({
        let first = pending_inventory(source);
        let ready = first is None || write.ensures(first.unwrap(),Ok(()));
        if verify && !same {
            let prefix = match source {
                Generation::Check(_) => "generated workflow drift: "@,
                Generation::Full => "generated full CI workflow drift: "@,
                Generation::Release => "generated release workflow drift: "@,
            };
            out matches Err(e) && e@ == prefix + path@
        } else if verify && first is Some {
            out matches Err(e) && e@ == "generated initial inventory drift: "@ + first.unwrap().0@
        } else {
            match out {
                Ok(changed) => changed == (!same || first is Some)
                    && ready && (same || write.ensures((path,data),Ok(()))),
                Err(e) => (first is Some && write.ensures(first.unwrap(),Err(e)))
                    || (ready && !same && write.ensures((path,data),Err(e))),
            }
        }
    }),
{
    let (prefix,initial) = match source {
        Generation::Check(item) => ("generated workflow drift: ",item),
        Generation::Full => ("generated full CI workflow drift: ",None),
        Generation::Release => ("generated release workflow drift: ",None),
    };
    let write_workflow = match output_change(same,verify) {
        OutputChange::Keep => false,
        OutputChange::Drift => return Err(String::from_str(prefix).concat(path)),
        OutputChange::Write => true,
    };
    let mut changed = false;
    if let Some((name,bytes,current)) = initial {
        match output_change(current,verify) {
            OutputChange::Keep => {},
            OutputChange::Drift => return Err(String::from_str("generated initial inventory drift: ").concat(name)),
            OutputChange::Write => {
                let result = write(name,bytes);
                assert(write.ensures((name,bytes),result));
                result?;
                changed = true;
            },
        }
    }
    if write_workflow {
        let result = write(path,data);
        assert(write.ensures((path,data),result));
        result?;
        changed = true;
    }
    Ok(changed)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    codec::decode,
    files::{no_symlink_parents, relative_path},
};
#[cfg(not(verus_keep_ghost))]
mod allocation;
#[cfg(verus_keep_ghost)]
use super::allocation;
#[cfg(not(verus_keep_ghost))]
mod budget;
#[cfg(not(verus_keep_ghost))]
pub use budget::run_budget;
#[cfg(not(verus_keep_ghost))]
mod branch_creation;
#[cfg(not(verus_keep_ghost))]
mod codec;
#[cfg(not(verus_keep_ghost))]
mod incremental_receipts;
#[cfg(not(verus_keep_ghost))]
mod input_siblings;
#[cfg(not(verus_keep_ghost))]
mod path_units;
#[cfg(not(verus_keep_ghost))]
mod scoped;
#[cfg(not(verus_keep_ghost))]
mod selected_checkout;
#[cfg(not(verus_keep_ghost))]
pub mod selected_jobs;
#[cfg(not(verus_keep_ghost))]
mod worktree_manifest;
#[cfg(not(verus_keep_ghost))]
pub use codec::value_digest;
#[cfg(not(verus_keep_ghost))]
mod files;
#[cfg(not(verus_keep_ghost))]
pub mod initial;
#[cfg(not(verus_keep_ghost))]
pub mod landed_report;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Deserializer, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
mod actions_lock;
#[cfg(not(verus_keep_ghost))]
mod active_publisher;
#[cfg(not(verus_keep_ghost))]
mod artifact_source;
#[cfg(not(verus_keep_ghost))]
pub mod cache;
#[cfg(not(verus_keep_ghost))]
mod cache_action;
#[cfg(not(verus_keep_ghost))]
mod check_inputs;
#[cfg(not(verus_keep_ghost))]
use verified_literals::valid_cache_preparation;
#[cfg(not(verus_keep_ghost))]
pub mod downloads;
#[cfg(not(verus_keep_ghost))]
mod event_git;
#[cfg(not(verus_keep_ghost))]
pub mod full;
#[cfg(not(verus_keep_ghost))]
mod gather;
#[cfg(not(verus_keep_ghost))]
pub mod gating;
#[cfg(not(verus_keep_ghost))]
pub mod inventory;
#[cfg(not(verus_keep_ghost))]
pub mod migrate;
#[cfg(not(verus_keep_ghost))]
#[doc(hidden)]
pub mod native_inputs;
#[cfg(not(verus_keep_ghost))]
mod observed;
#[cfg(not(verus_keep_ghost))]
mod preparation;
#[cfg(not(verus_keep_ghost))]
pub mod release;
#[cfg(not(verus_keep_ghost))]
mod requirements;
#[cfg(not(verus_keep_ghost))]
pub mod run_trace;
#[cfg(not(verus_keep_ghost))]
mod runtime_session;
#[cfg(not(verus_keep_ghost))]
pub mod startup;
#[cfg(not(verus_keep_ghost))]
mod storage;
#[cfg(not(verus_keep_ghost))]
pub mod units;
#[cfg(not(verus_keep_ghost))]
pub mod verified_download;
#[cfg(not(verus_keep_ghost))]
pub mod verified_inventory;
#[cfg(not(verus_keep_ghost))]
pub mod verified_literals;

#[cfg(not(verus_keep_ghost))]
const MARKER: &str = "# chrono-ci: owned github-actions/v1\n";
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Config {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub persistent_cache: Option<cache::Config>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub selected_preparation: Option<check_inputs::SelectedPreparation>,
    pub schema: String,
    pub workflow_path: String,
    pub name: String,
    pub runs_on: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub workflow_call_only: bool,
    pub push_branches: Vec<String>,
    pub pull_request_branches: Vec<String>,
    pub branch_creation_base_ref: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub push_baselines: Vec<PushBaseline>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub checkout_action: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub upload_artifact_action: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub include_hidden_files: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub retention_delivery: bool,
    pub timeout_minutes: u32,
    pub bootstrap: Vec<String>,
    pub runner: String,
    pub generator: String,
    pub check_config: String,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "string_present"
    )]
    pub facts_config: Option<String>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "inventory_present"
    )]
    pub initial_inventory: Option<InitialInventory>,
    pub context_path: String,
    pub artifact_directory: String,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "string_present"
    )]
    pub failure_artifact_directory: Option<String>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5c96fae6c62115650a0cf1e6f4b1d4019903f028d4d71bc242e8811176e28846 Deserializes an explicitly supplied initial inventory.
fn inventory_present<'de, D: Deserializer<'de>>(
    d: D,
) -> Result<Option<InitialInventory>, D::Error> {
    InitialInventory::deserialize(d).map(Some)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7323e6c065f3315342f11252382ec213f00c0021cd03486a36d845b275b8b121 Distinguishes a serialized string from an absent field.
fn string_present<'de, D: Deserializer<'de>>(d: D) -> Result<Option<String>, D::Error> {
    String::deserialize(d).map(Some)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary bf7df4ec09330cab37b11503845e6a2ecb5696a46756ee4ebb70c943bdb9f02a Quotes a YAML scalar via serde_json string escaping.
fn scalar(s: &str) -> String {
    serde_json::to_string(s).expect("string serialization")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6c87571c47e51da5b175cdefe86f968d71cd93025e9293d934ea3b1bd69dc29e Presents the shell_bytes result as UTF-8 for workflow rendering.
fn shell(s: &str) -> String {
    String::from_utf8(shell_bytes(s.as_bytes())).expect("quoting preserves UTF-8")
}
#[cfg(not(verus_keep_ghost))]
use verified_literals::{full_oid, hex_content};
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5e7115ea163b138c38f5bce37bf95c2a01d6134e3515359feaa9fddfbb82274d Splits the final @ for check_action. A commit suffix cannot contain @.
fn action(s: &str, repo: &str) -> Result<(), String> {
    check_action(s.rsplit_once('@'), repo)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8477c1513dc77dee8ced78b3e9e2da2a7fc36fbfc93e9cfa495fa2c055c3cb7a Reads a filesystem configuration and decodes it before policy validation.
pub fn load(path: &Path) -> Result<Config, String> {
    let c: Config = decode(&fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?)?;
    validate(&c)?;
    Ok(c)
}
#[cfg(not(verus_keep_ghost))]
enum Projection {
    Units(units::Config),
    Check(Config),
    CacheAction(cache_action::Config),
    Full(full::Config),
    Release(release::Config),
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 887e72947f18e656643221450bd8022cfc7c4ff8e414ba1c6c470c61e8259c8c Reads the host file for projection decoding.
fn load_projection(path: &Path) -> Result<Projection, String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    decode_projection(&bytes)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2ab9d89471fee748c09e2e36efb2b8b374023ed9a4382fdd7004b1d790b38350 Moves the same unique-key JSON value into the typed decoder selected by projection_kind.
fn decode_projection(bytes: &[u8]) -> Result<Projection, String> {
    let value = codec::json(bytes)?;
    match projection_kind(value["schema"].as_str()) {
        ProjectionKind::Units => {
            let c = codec::from_json(value)?;
            units::validate(&c)?;
            Ok(Projection::Units(c))
        }
        ProjectionKind::Release => release::decode_config(value).map(Projection::Release),
        ProjectionKind::CacheAction => codec::from_json(value).map(Projection::CacheAction),
        ProjectionKind::Full => {
            let c = codec::from_json(value)?;
            full::validate(&c)?;
            Ok(Projection::Full(c))
        }
        ProjectionKind::Check => {
            let c = codec::from_json(value)?;
            validate(&c)?;
            Ok(Projection::Check(c))
        }
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f732fc27237bc8f15940bafe430ae4b26a2690a9e12cbb3a800e283bd3a27860 Supplies the non-full host policy to the ordered action checks.
fn validate(c: &Config) -> Result<(), String> {
    with_action_pins(c, || validate_policy(c, false))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5540b146989e3ad44fb9f76bfc692ebfdc358e9f1d0b839a5831ae2e2922c926 Projects both configuration fields at the last @ and passes the continuation to checked_pins.
fn with_action_pins<T>(c: &Config, next: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    checked_pins(
        c.checkout_action.rsplit_once('@'),
        c.upload_artifact_action.rsplit_once('@'),
        next,
    )
}
/// A colon cannot occur in a Git branch name.
#[cfg(not(verus_keep_ghost))]
const EVENT_DEFAULT: &str = ":default";

#[cfg(not(verus_keep_ghost))]
impl Config {
    // verus-boundary ff913a60932fe3041b07c9f1cf6204b87c7b1d58313a61f15b691997b1f2c443 Projects the configured branch list into names_batch with the event-default sentinel.
    fn selects_event_default(branches: &[String]) -> bool {
        uses_event_default(branches)
    }

    // verus-boundary 11763cae8c38cc90fd2b80e0d8370f101a5f2f96a4838afdc35d1f0c835fc588 Projects the event default branch for creation_reference.
    pub fn branch_creation_reference(&self, payload: &Value) -> Result<String, String> {
        creation_reference(
            &self.branch_creation_base_ref,
            payload["repository"]["default_branch"].as_str(),
        )
    }

    // verus-boundary dafb6f7488890c10d320ae38bae43282441cf8a64292b0e72bbe8e03e037ceb6 Renders branch expressions for events selecting the live repository default.
    fn event_condition(&self) -> String {
        workflow_event_condition(&self.push_branches, &self.pull_request_branches)
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary aca17edbf626a2e124d9e70641e124a13f1daf864fff2a1ab64360888a79a2b4 Projects host paths and branch declarations into policy_owned, overlap, integration_target and target_filter. Normalizes baseline prefixes to match Actions startsWith.
fn validate_policy(c: &Config, full_policy: bool) -> Result<(), String> {
    let steps = workflow_policy_order();
    crate::verified_literals::visit(false, steps.len(), |target, i| {
        match steps[i] {
            WorkflowPolicyStep::Provider => {
                workflow_provider(&c.schema, c.facts_config.as_deref())?;
            }
            WorkflowPolicyStep::Preparation => {
                if let Some(preparation) = &c.selected_preparation {
                    preparation.validate(c.timeout_minutes)?;
                }
            }
            WorkflowPolicyStep::Paths => {
                for p in [
                    &c.workflow_path,
                    &c.runner,
                    &c.generator,
                    &c.check_config,
                    &c.context_path,
                ] {
                    relative_path(p)?;
                }
            }
            WorkflowPolicyStep::Ownership => {
                workflow_path_policy(&c.workflow_path)?;
                workflow_host_ownership(full_policy, &c.check_config, &c.context_path)?;
            }
            WorkflowPolicyStep::Artifacts => {
                for directory in
                    std::iter::once(&c.artifact_directory).chain(&c.failure_artifact_directory)
                {
                    if !path_ends(directory, "/") {
                        return Err("artifact directories must end /".into());
                    }
                    relative_path(directory.trim_end_matches('/'))?;
                }
                workflow_context_path(&c.context_path, &c.artifact_directory)?;
            }
            WorkflowPolicyStep::Facts => {
                if let Some(path) = &c.facts_config {
                    relative_path(path)?;
                    facts_ownership(
                        path,
                        &c.artifact_directory,
                        &c.context_path,
                        &c.runner,
                        &c.generator,
                        c.initial_inventory
                            .as_ref()
                            .map(|initial| initial.path.as_str()),
                    )?;
                }
            }
            WorkflowPolicyStep::Inventory => {
                if let Some(initial) = &c.initial_inventory {
                    relative_path(&initial.path)?;
                    initial.profile.validate()?;
                    inventory_ownership(
                        &initial.path,
                        &c.artifact_directory,
                        &[
                            &c.check_config,
                            &c.context_path,
                            &c.runner,
                            &c.generator,
                            &initial.profile.host_config,
                        ],
                        &initial.profile.judges,
                    )?;
                }
            }
            WorkflowPolicyStep::Settings => {
                workflow_settings(
                    &c.name,
                    &c.runs_on,
                    c.push_branches.len(),
                    c.pull_request_branches.len(),
                    c.timeout_minutes,
                    &c.bootstrap,
                )?;
            }
            WorkflowPolicyStep::Branches => {
                let target = integration_target(&c.push_branches, &c.pull_request_branches)?;
                for (push, branches) in
                    [(true, &c.push_branches), (false, &c.pull_request_branches)]
                {
                    if target {
                        for branch in branches {
                            let excluded = branch.strip_prefix('!');
                            if !target_filter(push, excluded.is_some(), excluded.unwrap_or(branch))
                            {
                                return Err(format!(
                                    "filter {branch:?} conflicts with integration/** targets"
                                ));
                            }
                        }
                    }
                    if Config::selects_event_default(branches)
                        && branches
                            .iter()
                            .any(|branch| branch != EVENT_DEFAULT && !literal_event_branch(branch))
                    {
                        return Err(
                            "default branch selection takes literal additional branch names".into(),
                        );
                    }
                }
                if !creation_baseline_allowed(&c.branch_creation_base_ref) {
                    return Err("branch creation requires explicit refs/heads/... baseline".into());
                }
                return Ok(target);
            }
            WorkflowPolicyStep::Baselines => {
                for (i, rule) in c.push_baselines.iter().enumerate() {
                    // GitHub Actions startsWith in the standalone job is case-insensitive.
                    check_baseline(
                        target,
                        &rule.ref_prefix,
                        &rule.base_ref,
                        &c.push_baselines[..i],
                    )?;
                }
            }
        }
        Ok(target)
    })
    .map(drop)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a5695313dee1a627efebfbc8f4ef16414d9d69300a48aa95b518d9af4791638b Projects validated single-check cache and workflow registration into the existing job anchors.
pub fn render(c: &Config, config_path: &str) -> Result<String, String> {
    let job = selected_cache_job(
        with_action_pins(c, || {
            render_job(c, config_path, None, "chrono-check", false, None)
        }),
        c.persistent_cache.as_ref(),
        |cache| {
            cache::validate(cache, &["check".to_owned()].into_iter().collect())?;
            if let Some(consumer) = cache.jobs.get("check") {
                let saves = consumer.save_caches.as_ref().unwrap_or(&consumer.caches);
                if !cache::single_check_saves(saves.len(), cache.protected_save.is_some()) {
                    return Err("single-check cache writers require protected_save".into());
                }
            }
            Ok(())
        },
        |job, cache| {
            cache::project(
                cache,
                "check",
                job,
                "          persist-credentials: true\n",
                "Bootstrap registered tools",
                "Canonical harness check",
                None,
                None,
                Some("Preserve actual check evidence"),
            )
        },
    )?;
    let header = render_header(c, None, false, MARKER);
    let job = job.replacen("github.event.deleted != true", &c.event_condition(), 1);
    Ok(format!("{header}jobs:\n  check:\n{job}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7e0d2b483a66e554c12cdcb369e73465461e6afed3b73687524bce9d24150e64 Serializes permissions and the selected workflow triggers including collection dispatch.
fn render_header(
    c: &Config,
    scope: Option<&crate::units::Scope>,
    read_actions: bool,
    marker: &str,
) -> String {
    workflow_header_text(
        marker,
        &scalar(&c.name),
        c.workflow_call_only,
        matches!(scope, Some(crate::units::Scope::Collect { .. })),
        read_actions,
        &c.push_branches,
        &c.pull_request_branches,
        |branches| serde_json::to_string(branches).unwrap(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e7837739f8541aa53832d81bd7174330356e3c5219c4603df67c10eb0671ff6c Formats the selected scope, pinned checkout and artifact_hidden_files decisions for the GitHub job.
fn render_job(
    c: &Config,
    config_path: &str,
    scope: Option<&crate::units::Scope>,
    artifact_prefix: &str,
    full_policy: bool,
    standalone: Option<(&str, &str)>,
) -> Result<String, String> {
    validate_policy(c, full_policy)?;
    relative_path(config_path)?;
    if c.initial_inventory
        .as_ref()
        .is_some_and(|p| overlap(&p.path, config_path))
    {
        return Err("initial inventory output collides with CI source".into());
    }
    let bootstrap = c
        .bootstrap
        .iter()
        .map(|v| shell(v))
        .collect::<Vec<_>>()
        .join(" ");
    let check = {
        let suffix = match workflow_command(scope, standalone.map(|(output, _)| output)) {
            WorkflowCommand::All => String::new(),
            WorkflowCommand::Unit(unit) => format!(" '--unit' {}", shell(unit)),
            WorkflowCommand::Collect => " '--collect'".into(),
            WorkflowCommand::CollectWhen(output) => {
                format!(" ${{{{ needs.detect.outputs.{output} == '' && '--collect' || '' }}}}")
            }
        };
        let credentials = workflow_credential(scope);
        format!(
            "      - name: Canonical harness check\n        shell: bash\n        env:\n          CHRONO_CHECK_SOURCE: ci\n          CHRONO_WORKFLOW_REVISION: ${{{{ github.workflow_sha }}}}\n{credentials}        run: |\n          {} 'check'{suffix}\n",
            shell(&c.runner)
        )
    };
    let job_name = if scope.is_some() {
        format!("    name: {}\n", scalar(&c.name))
    } else {
        String::new()
    };
    let checkout_ref = workflow_checkout_ref(scope.is_some(), c.workflow_call_only);
    let rendered = format!(
        r#"{job_name}    if: ${{{{ github.event.deleted != true }}}}
    runs-on: {runs_on}
    timeout-minutes: {timeout}
    steps:
      - name: Check out exact candidate
        uses: {checkout}
        with:
          ref: ${{{{ {checkout_ref} }}}}
          fetch-depth: 0
          persist-credentials: true
      - name: Bootstrap registered tools
        shell: bash
        run: |
          {bootstrap}
{check}      - name: Preserve actual check evidence
        id: chrono_evidence_upload
        if: ${{{{ always() }}}}
        uses: {upload}
        with:
          name: {artifact_prefix}-${{{{ github.run_id }}}}-${{{{ github.run_attempt }}}}
          path: {artifacts}
          if-no-files-found: error
{hidden_files}"#,
        runs_on = scalar(&c.runs_on),
        timeout = c.timeout_minutes,
        checkout = c.checkout_action,
        upload = c.upload_artifact_action,
        hidden_files = artifact_hidden_files(c.include_hidden_files),
        artifacts = scalar(&c.artifact_directory)
    );
    let rendered = if let Some(directory) = separate_failed_upload(
        c.failure_artifact_directory.as_deref(),
        &c.artifact_directory,
    ) {
        format!(
            "{rendered}      - name: Preserve failed job diagnostics\n        if: ${{{{ failure() }}}}\n        uses: {}\n        with:\n          name: diagnostics-{artifact_prefix}-${{{{ github.run_id }}}}-${{{{ github.run_attempt }}}}\n          path: {}\n          if-no-files-found: error\n{}",
            c.upload_artifact_action,
            scalar(directory),
            artifact_hidden_files(c.include_hidden_files)
        )
    } else {
        rendered
    };
    let rendered = if c.retention_delivery {
        let ((profile, selected), standalone) =
            retention_target(&c.check_config, scope, standalone);
        let delivery = |profile: &str, scope: &str| {
            format!(
                "{} retention --host-root . --delivered-check {} --scope {} --artifact-id-env CHRONO_DELIVERED_ARTIFACT --artifact-digest-env CHRONO_DELIVERED_DIGEST",
                shell(&c.runner),
                shell(profile),
                shell(scope)
            )
        };
        let ordinary = delivery(profile, selected);
        let command = match standalone {
            Some((output, profile)) => format!(
                "if [[ '${{{{ needs.detect.outputs.{output} != '' }}}}' == true ]]; then\n            {}\n          else\n            {ordinary}\n          fi",
                delivery(profile, "all")
            ),
            None => ordinary,
        };
        format!(
            "{rendered}      - name: Acknowledge delivered original evidence\n        if: ${{{{ always() && steps.chrono_evidence_upload.outcome == 'success' }}}}\n        shell: bash\n        env:\n          CHRONO_DELIVERED_ARTIFACT: ${{{{ steps.chrono_evidence_upload.outputs.artifact-id }}}}\n          CHRONO_DELIVERED_DIGEST: ${{{{ steps.chrono_evidence_upload.outputs.artifact-digest }}}}\n        run: |\n          {command}\n",
        )
    } else {
        rendered.replace("        id: chrono_evidence_upload\n", "")
    };
    Ok(rendered)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary af138b2e617e67d3a5f591fc823e9f217ed40d715a2e58118f2688998ba2074b Projects checked filesystem reads, NotFound and UTF-8 decoding into check_output and formats its size diagnostic.
fn output_preflight(root: &Path, path: &str, expected: &str, marker: &str) -> Result<bool, String> {
    check_output(
        path,
        expected,
        marker,
        |path| match fs::read(no_symlink_parents(root, path)?) {
            Ok(bytes) => Ok(String::from_utf8(bytes).map(Some).map_err(|_| ())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Ok(None)),
            Err(e) => Err(e.to_string()),
        },
        |path, bytes| {
            format!(
                "GitHub workflow exceeds 500 KB: {path} ({bytes} bytes); split the registered workflow"
            )
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5ded697e60bf86682fec4d67741c8d57aa8b328d4e682c38e7ce41fc9090ae0e Opens an exclusive file under checked parents and supplies write, sync and rename to staged_output.
fn write_file(root: &Path, path: &str, bytes: &[u8]) -> Result<(), String> {
    let target = no_symlink_parents(root, path)?;
    let parent = target.parent().ok_or("no output parent")?;
    fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    let temp = parent.join(format!(".chrono-ci-{}.tmp", std::process::id()));
    let mut opts = fs::OpenOptions::new();
    use std::io::Write;
    let f = opts
        .write(true)
        .create_new(true)
        .open(&temp)
        .map_err(|e| e.to_string())?;
    let result = staged_output(
        &f,
        bytes,
        |file, bytes| {
            let mut file = *file;
            file.write_all(bytes).map_err(|e| e.to_string())
        },
        |file| file.sync_all().map_err(|e| e.to_string()),
        || fs::rename(&temp, &target).map_err(|e| e.to_string()),
    );
    if result.is_err() {
        let _ = fs::remove_file(temp);
    }
    result
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1bbec65d9772c9e81ed6b6e56a6b2dc1251ddecf7c98f72b0e5651ba8d960975 Supplies the optional registration and serde JSON encoder to inventory_bytes.
fn inventory_output(c: &Config) -> Result<Option<(&str, Vec<u8>)>, String> {
    inventory_bytes(c.initial_inventory.as_ref(), |profile| {
        serde_json::to_vec_pretty(profile).map_err(|e| e.to_string())
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e9b71c63aed0f10ae3e00421a01dbdb6cf7ce91b05fd0f1ef74aff2a6f32fdea Supplies no_symlink_parents and the actual bytes, absence or read error to inventory_status.
fn inventory_preflight(
    root: &Path,
    initial: Option<&(&str, Vec<u8>)>,
    usage: InventoryUse,
) -> Result<bool, String> {
    inventory_status(initial, usage, |path| {
        let target = no_symlink_parents(root, path)?;
        match fs::read(target) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.to_string()),
        }
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2e6956b6c7cb312ba67d10f126d483532efb3d88300503027cb87ad04c78bf26 Adapts decoded profiles, workflow then inventory observations and filesystem writes to release_path and publish_generation.
pub fn generate(root: &Path, config_path: &str, verify: bool) -> Result<bool, String> {
    let c = match load_projection(&no_symlink_parents(root, config_path)?)? {
        Projection::Check(c) => c,
        Projection::CacheAction(c) => return cache_action::generate(root, config_path, &c, verify),
        Projection::Units(c) => return units::generate(root, config_path, &c, verify),
        Projection::Full(c) => return full::generate(root, config_path, &c, verify),
        Projection::Release(c) => {
            release_path(config_path)?;
            return release::generate(root, &c, verify);
        }
    };
    let (rendered, ()) = generation_inputs(render(&c, config_path), |_| {
        cache::validate_registry(root, c.persistent_cache.as_ref(), true)
    })?;
    let (same, (initial, initial_same)) = generation_inputs(
        output_preflight(root, &c.workflow_path, &rendered, MARKER),
        |_| {
            generation_inputs(inventory_output(&c), |input| {
                inventory_preflight(root, input.as_ref(), InventoryUse::Generate)
            })
        },
    )?;
    publish_generation(
        Generation::Check(
            initial
                .as_ref()
                .map(|(path, bytes)| (*path, bytes.as_slice(), initial_same)),
        ),
        verify,
        &c.workflow_path,
        rendered.as_bytes(),
        same,
        |path, bytes| write_file(root, path, bytes),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b757779d37120342bed00cc5ce21511c9f34f8c10bb5537827b8d8f5ae47c594 Reads host configuration and passes the preflighted inventory, adopted config and workflow to initialize_output.
pub fn init(root: &Path, input: &Path) -> Result<bool, String> {
    let incoming = match load_projection(input)? {
        Projection::Check(c) => c,
        Projection::CacheAction(_) => {
            return Err(
                "register the native cache action under .chrono-harness/ci/ and use generate"
                    .into(),
            );
        }
        Projection::Units(c) => return units::init(root, c),
        Projection::Full(c) => return full::init(root, c),
        Projection::Release(c) => return release::init(root, c),
    };
    let path = ".chrono-harness/ci/github.json";
    let dest = no_symlink_parents(root, path)?;
    let existing = dest.exists();
    let c = if existing { load(&dest)? } else { incoming };
    let rendered = render(&c, path)?;
    cache::validate_registry(root, c.persistent_cache.as_ref(), true)?;
    let same = output_preflight(root, &c.workflow_path, &rendered, MARKER)?;
    let initial = inventory_output(&c)?;
    let initial_same =
        inventory_preflight(root, initial.as_ref(), InventoryUse::Init { existing })?;
    let inventory = initial
        .as_ref()
        .filter(|_| !initial_same)
        .map(|(path, bytes)| (*path, bytes.as_slice()));
    initialize_output(
        inventory,
        !existing,
        (&c.workflow_path, rendered.as_bytes(), same),
        || {
            write_file(
                root,
                path,
                &(serde_json::to_string_pretty(&c).map_err(|e| e.to_string())? + "\n").into_bytes(),
            )
        },
        |path, bytes| write_file(root, path, bytes),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 766113b2f1c9509fcb711f96c274b1f1dac8ae38a0c9f269b1eb778d51c441b3 Binds the single-check event and revision to the continuation after checked_pins.
pub fn prepare(
    root: &Path,
    c: &Config,
    event: &str,
    payload: &Value,
    workflow_revision: &str,
) -> Result<Value, String> {
    with_action_pins(c, || {
        prepare_policy(root, c, event, payload, workflow_revision, false)
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 62beccb7cecef16b3469d5ef47f37f6a62d75e8b461c5ce837c9a34e23af3f33 Supplies the native event and workflow revision to fixed preparation without a detector override.
fn prepare_policy(
    root: &Path,
    c: &Config,
    event: &str,
    payload: &Value,
    workflow_revision: &str,
    full_policy: bool,
) -> Result<Value, String> {
    prepare_policy_fixed(
        root,
        c,
        event,
        payload,
        workflow_revision,
        full_policy,
        None,
        false,
    )
}

verus! {
/// A PR checks the workflow merge commit, while the event head identifies
/// its second parent. A push or manual dispatch uses the original event OID.
pub(crate) fn preparation_candidate<'a>(
    event: &str, after: Option<&'a str>, manual: Option<&'a str>, revision: &'a str,
) -> (out: &'a str)
    ensures out@ == if event@ == "pull_request"@ { revision@ }
        else if event@ == "push"@ && after is Some { after.unwrap()@ }
        else if event@ == "workflow_dispatch"@ && manual is Some { manual.unwrap()@ }
        else { ""@ },
{
    if event == "pull_request" {
        revision
    } else {
        let id = if event == "push" { after }
            else if event == "workflow_dispatch" { manual }
            else { None };
        match id { Some(candidate) => candidate, None => "" }
    }
}

pub(crate) fn detector_range<'a>(
    initial: Option<bool>, base: Option<&'a str>, candidate: Option<&'a str>, source: Option<&'a str>,
) -> (out: Result<(bool, Option<&'a str>, &'a str, &'a str), &'static str>)
    ensures match (initial, candidate, source) {
        (None, _, _) => out == Err::<_, &str>("detector initial missing"),
        (Some(_), None, _) => out == Err::<_, &str>("event missing string input"),
        (Some(_), Some(_), None) => out == Err::<_, &str>("detector source missing"),
        (Some(i), Some(c), Some(s)) => out == Ok::<_, &str>((i, base, c, s)),
    },
{
    let Some(initial) = initial else { return Err("detector initial missing"); };
    let Some(candidate) = candidate else { return Err("event missing string input"); };
    let Some(source) = source else { return Err("detector source missing"); };
    Ok((initial, base, candidate, source))
}

pub(crate) fn manual_initial(boolean: Option<bool>, text: Option<&str>) -> (out: Result<bool, &'static str>)
    ensures match boolean {
        Some(value) => out == Ok::<_, &str>(value),
        None => if text matches Some(value) && value@ == "true"@ { out == Ok::<_, &str>(true) }
            else if text matches Some(value) && value@ == "false"@ { out == Ok::<_, &str>(false) }
            else { out == Err::<_, &str>("manual initial must be explicit boolean") },
    },
{
    match boolean {
        Some(value) => Ok(value),
        None => match text {
            Some(value) if value == "true" => Ok(true),
            Some(value) if value == "false" => Ok(false),
            _ => Err("manual initial must be explicit boolean"),
        },
    }
}
}

#[allow(clippy::too_many_arguments)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 693a462b264b7e607dc9710cee8071186e5c9c0daff8f7aac93f26f4d8744ba6 Reads Git commits, refs and parents for full_oid, push_base, initial_branch and manual_base and retains the observed check range.
fn prepare_policy_fixed(
    root: &Path,
    c: &Config,
    event: &str,
    payload: &Value,
    workflow_revision: &str,
    full_policy: bool,
    detection: Option<&Value>,
    standalone_branch: bool,
) -> Result<Value, String> {
    validate_policy(c, full_policy)?;
    if !full_oid(workflow_revision) {
        return Err("workflow source revision must be full OID".into());
    }
    let event_candidate = preparation_candidate(
        event,
        payload["after"].as_str(),
        payload["inputs"]["candidate"].as_str(),
        workflow_revision,
    );
    let facts = event_git::EventGit::new(root, c, event_candidate)?;
    let result = (|| {
        let string = |v: &Value| {
            v.as_str()
                .map(str::to_string)
                .ok_or_else(|| "event missing string input".to_string())
        };
        let (initial, base, candidate, source) = if let Some(d) = detection {
            let (initial, base, candidate, source) = detector_range(
                d["initial"].as_bool(),
                d["base"].as_str(),
                d["candidate"].as_str(),
                d["source"].as_str(),
            )?;
            (
                initial,
                base.map(str::to_owned),
                candidate.to_owned(),
                source,
            )
        } else {
            match event {
                "push" => {
                    if payload["deleted"].as_bool() == Some(true) {
                        return Err("branch deletion has no candidate".into());
                    }
                    // EventGit::new already required this exact push candidate to be a full OID.
                    let candidate = event_candidate.to_owned();
                    let before = payload["before"]
                        .as_str()
                        .ok_or("event missing string input")?;
                    match push_base(
                        before,
                        payload["created"] == true,
                        payload["ref"].as_str(),
                        &c.push_baselines,
                        |reference| facts.check_ref(reference),
                    )? {
                        PushBase::Configured(reference) => (
                            false,
                            Some(facts.remote_baseline(reference)?),
                            candidate,
                            "push-configured-baseline-ref",
                        ),
                        PushBase::Creation(event_ref) => {
                            let baseline = c.branch_creation_reference(payload)?;
                            if initial_branch(event_ref == baseline, standalone_branch, || {
                                Ok::<_, String>(facts.parents(&candidate)?.is_empty())
                            })? {
                                (true, None, candidate, "baseline-creation-initial-inventory")
                            } else {
                                let base = facts.remote_baseline(&baseline)?;
                                (false, Some(base), candidate, "branch-creation-baseline-ref")
                            }
                        }
                        PushBase::Before => (
                            false,
                            Some(before.to_owned()),
                            candidate,
                            "push-before-after",
                        ),
                    }
                }
                "pull_request" => {
                    let head = string(&payload["pull_request"]["head"]["sha"])?;
                    let base = facts.pull_request_baseline(workflow_revision, &head)?;
                    (
                        false,
                        Some(base),
                        workflow_revision.to_owned(),
                        "pr-workflow-merge-tree",
                    )
                }
                "workflow_dispatch" => {
                    let value = &payload["inputs"]["initial"];
                    let initial = manual_initial(value.as_bool(), value.as_str())?;
                    let base = payload["inputs"]["base"].as_str().unwrap_or("");
                    let use_base = manual_base(initial, base.is_empty())?;
                    (
                        initial,
                        use_base.then(|| base.to_string()),
                        string(&payload["inputs"]["candidate"])?,
                        "manual-explicit",
                    )
                }
                _ => return Err(format!("unsupported event: {event}")),
            }
        };
        if !initial && base.is_none() {
            return Err("base required".into());
        }
        facts.require_commit(&candidate)?;
        if let Some(base) = &base {
            facts.require_commit(base)?
        }
        if facts.head()?.trim() != candidate {
            return Err("checkout is not exact event candidate".into());
        }
        if initial && !facts.parents(&candidate)?.is_empty() {
            return Err(if source == "baseline-creation-initial-inventory" {
            "baseline-creation candidate has parents and no prior baseline; supply an explicit range via workflow_dispatch or check --base/--candidate"
        } else {
            "initial candidate has parents"
        }.into());
        }
        Ok(
            json!({"schema":"chrono-ci-inputs/v1","event":event,"source":source,"mode":if initial {"initial-inventory"} else {"delta"},"workflow_source_revision":workflow_revision,"base":base,"candidate":candidate,"event_head":if event == "pull_request" {string(&payload["pull_request"]["head"]["sha"])?} else {candidate.clone()},"initial":initial,"canonical_argv":vec![c.runner.clone(),"check".into()]}),
        )
    })();
    match result {
        Ok(mut context) => {
            facts.record(&mut context)?;
            facts.close()?;
            Ok(context)
        }
        Err(error) => Err(facts.error("E_CI_GIT", error)),
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2293ba025c079006d1f95135ca865172ff4942f302bc873298087463ca296fde Routes CLI command spellings, stdin and paired options through cli_option to registered native operations.
pub fn dispatch(args: &[String]) -> Result<String, String> {
    if matches!(args, [name] if name == "classify-workflow-dispatch") {
        return active_publisher::classify_dispatch();
    }
    if matches!(args, [name] if name == "trace-run-v1") {
        return run_trace::dispatch();
    }
    if args
        .first()
        .is_some_and(|name| name == "verify-active-publisher")
    {
        return active_publisher::dispatch(&args[1..]);
    }
    if args.first().is_some_and(|name| name == "landed-report") {
        return landed_report::command(args);
    }
    if args.first().is_some_and(|name| name == "worktree-origin") {
        let [_, flag, path] = args else {
            return Err("expected worktree-origin --context PATH".into());
        };
        if flag != "--context" {
            return Err("expected worktree-origin --context PATH".into());
        }
        let bytes =
            fs::read(path).map_err(|error| format!("read local worktree context: {error}"))?;
        let origin = full::WorktreeOrigin::from_context(&bytes)?;
        return Ok(format!("{}\n", origin.pull_request_line()?));
    }
    if args
        .first()
        .is_some_and(|name| name == "protected-artifacts")
    {
        let [_, flag, parent] = args else {
            return Err("expected protected-artifacts --stage-parent DIR".into());
        };
        if flag != "--stage-parent" {
            return Err("expected --stage-parent".into());
        }
        return artifact_source::run(parent);
    }
    if args.first().is_some_and(|arg| arg == "source-tool-route") {
        return selected_checkout::source_tool(args);
    }
    if matches!(
        args.first().map(String::as_str),
        Some(
            "isolate-required-job"
                | "isolate-detected-job"
                | "isolate-selected-job"
                | "isolate-optional-job"
        )
    ) {
        return selected_checkout::dispatch(args);
    }
    if args.first().map(String::as_str) == Some("sibling-files") {
        let [_, suffix] = args else {
            return Err("expected sibling-files SUFFIX".into());
        };
        let patterns: Vec<String> =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        return serde_json::to_string(&input_siblings::native::select(suffix, &patterns)?)
            .map_err(|e| e.to_string());
    }
    if args.first().map(String::as_str) == Some("worktree-inventory") {
        if args.len() != 1 {
            return Err("expected worktree-inventory".into());
        }
        return worktree_manifest::worktree_inventory(Path::new("."));
    }
    if args.first().map(String::as_str) == Some("worktree-tree") {
        let [_, format] = args else {
            return Err("expected worktree-tree sha1|sha256".into());
        };
        return worktree_manifest::worktree_tree(Path::new("."), format);
    }
    if args.first().map(String::as_str) == Some("worktree-paths") {
        let [_, base, output] = args else {
            return Err("expected worktree-paths BASE OUTPUT".into());
        };
        return worktree_manifest::write_worktree_paths(Path::new("."), base, Path::new(output));
    }
    if matches!(
        args.first().map(String::as_str),
        Some("select-path-unit" | "select-path-units" | "read-changed-paths")
    ) {
        return path_units::dispatch(args);
    }
    if args.first().map(String::as_str) == Some("check-result-partition") {
        if args.len() != 1 {
            return Err("check-result-partition reads its request on stdin".into());
        }
        return inventory::result_partition(std::io::stdin().lock());
    }
    if matches!(
        args.first().map(String::as_str),
        Some("check-unit-receipts" | "record-unit" | "bind-units")
    ) {
        return incremental_receipts::dispatch(args);
    }
    if matches!(
        args.first().map(String::as_str),
        Some("allocate-batches" | "allocate-weighted-seconds" | "batch-dependencies")
    ) {
        return allocation::dispatch(args);
    }
    if args.first().map(String::as_str) == Some("budget-seconds") {
        return budget::dispatch(args);
    }
    if args.first().map(String::as_str) == Some("compare-scoped-unit") {
        return scoped::dispatch(args);
    }
    if args.first().map(String::as_str) == Some("production") {
        return gating::production(args);
    }
    if args.first().map(String::as_str) == Some("detect") {
        return gating::dispatch(args);
    }
    if args.first().map(String::as_str) == Some("check-inputs") {
        return check_inputs::dispatch(args);
    }
    if args == ["--version"] {
        return Ok(format!("{}\n", version_line(PACKAGE_VERSION)));
    }
    let command = args
        .first()
        .ok_or("use init/generate/verify/migrate --host-root H --config P")?;
    let mut opts = std::collections::BTreeMap::new();
    let mut i = 1;
    while i < args.len() {
        let k = &args[i];
        let v = args.get(i + 1).ok_or("missing option value")?;
        if !cli_option(k, opts.insert(k.as_str(), v.as_str()).is_none()) {
            return Err(format!("unknown/duplicate option {k}"));
        }
        i += 2
    }
    let root = PathBuf::from(*opts.get("--host-root").ok_or("--host-root required")?);
    let config = *opts.get("--config").ok_or("--config required")?;
    if command != "migrate" && opts.len() != 2 {
        return Err("extra arguments".into());
    }
    match command.as_str() {
        "test-inventory" => inventory::execute(&root, config),
        "migrate" => {
            let previous = *opts.get("--from").ok_or("--from required")?;
            migrate::migrate(
                &root,
                previous,
                previous_projection(previous, opts.get("--previous-config").copied()),
                config,
            )
        }
        "init" => Ok(format!(
            "initialized; changed={}\n",
            init(&root, Path::new(config))?
        )),
        "generate" | "verify" => Ok(format!(
            "{}; changed={}\n",
            command,
            generate(&root, config, command == "verify")?
        )),
        _ => Err("unknown command".into()),
    }
}
