//! Explicit units scheduled as jobs within one parent workflow.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::single_projection::{ascii_fold, unicode_control};
#[cfg(verus_keep_ghost)]
use super::single_projection::{fold_ascii_byte, is_unicode_control, uses_event_default};
#[cfg(not(verus_keep_ghost))]
use super::{fold_ascii_byte, is_unicode_control, uses_event_default};
#[cfg(verus_keep_ghost)]
use super::{identifier, identifier_byte};
#[cfg(not(verus_keep_ghost))]
use crate::verified_literals::identifier;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
pub const SCHEMA: &'static str = "chrono-github-units/v1";
pub const FULL_SCHEMA: &'static str = "chrono-github-units/v2";

pub fn template_update(same:bool,repository:bool,branch:bool,illegal:bool,range:bool,reflog:bool)
    -> (decision:Result<bool,&'static str>)
    ensures (decision is Ok) == (same || repository && branch && !illegal && !range && !reflog),
        decision is Ok ==> decision.unwrap() == !same,
        decision is Err ==> decision->Err_0@ == "template answers require a bound repository and valid default branch"@,
{
    if same { return Ok(false); }
    if repository && branch && !(illegal || range || reflog) { Ok(true) }
    else { Err("template answers require a bound repository and valid default branch") }
}

pub(crate) open spec fn template_repository_matches(repository:&str, template:&str) -> bool {
    &&& repository.spec_bytes().len() == template.spec_bytes().len()
    &&& forall|i:int| 0 <= i < repository.spec_bytes().len() ==>
        ascii_fold(#[trigger] repository.spec_bytes()[i]) == ascii_fold(template.spec_bytes()[i])
}

fn same_template_repository(repository:&str, template:&str) -> (same:bool)
    ensures same == template_repository_matches(repository,template),
{
    let repository_bytes = repository.as_bytes();
    let template_bytes = template.as_bytes();
    if repository_bytes.len() != template_bytes.len() { return false; }
    let mut i = 0;
    while i < repository_bytes.len()
        invariant
            repository_bytes@ == repository.spec_bytes(), template_bytes@ == template.spec_bytes(),
            i <= repository_bytes.len() == template_bytes.len(),
            forall|j:int| 0 <= j < i ==>
                ascii_fold(#[trigger] repository_bytes@[j]) == ascii_fold(template_bytes@[j]),
        decreases repository_bytes.len() - i,
    {
        if fold_ascii_byte(repository_bytes[i]) != fold_ascii_byte(template_bytes[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) open spec fn template_branch_character(ch:char) -> bool {
    !(unicode_control(ch) || ch == ' ' || ch == '~' || ch == '^' || ch == ':'
        || ch == '?' || ch == '*' || ch == '[' || ch == '\\')
}

pub(crate) open spec fn template_branch_pair(previous:char, current:char) -> bool {
    !(previous == '.' && current == '.' || previous == '@' && current == '{')
}

pub(crate) open spec fn valid_template_branch(branch:Seq<char>) -> bool {
    &&& branch.len() > 0
    &&& forall|i:int| 0 <= i < branch.len() ==> template_branch_character(#[trigger] branch[i])
    &&& forall|i:int| 1 <= i < branch.len() ==> template_branch_pair(branch[i-1], #[trigger] branch[i])
}

#[derive(PartialEq, Eq)]
enum TemplateBranchFault { Character, Dots, Reflog }

fn template_branch_fault(branch:&str) -> (fault:Option<TemplateBranchFault>)
    ensures
        fault is None ==> branch@.len() == 0 || valid_template_branch(branch@),
        fault is Some ==> !valid_template_branch(branch@),
        match fault {
            Some(TemplateBranchFault::Character) =>
                exists|i:int| 0 <= i < branch@.len() && !template_branch_character(#[trigger] branch@[i]),
            Some(TemplateBranchFault::Dots) =>
                exists|i:int| 1 <= i < branch@.len() && branch@[i-1] == '.' && #[trigger] branch@[i] == '.',
            Some(TemplateBranchFault::Reflog) =>
                exists|i:int| 1 <= i < branch@.len() && branch@[i-1] == '@' && #[trigger] branch@[i] == '{',
            None => true,
        },
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = branch.chars();
    let mut previous = '\0';
    let ghost mut i = 0int;
    loop
        invariant
            0 <= i <= branch@.len(), chars.remaining() == branch@.skip(i),
            previous == if i == 0 { '\0' } else { branch@[i-1] },
            forall|j:int| 0 <= j < i ==> template_branch_character(#[trigger] branch@[j]),
            forall|j:int| 1 <= j < i ==> template_branch_pair(branch@[j-1], #[trigger] branch@[j]),
        decreases branch@.len() - i,
    {
        let Some(ch) = chars.next() else { return None; };
        proof { assert(ch == branch@[i]); branch@.lemma_seq_skip_skip(i); }
        if is_unicode_control(ch) || matches!(ch, ' '|'~'|'^'|':'|'?'|'*'|'['|'\\') {
            assert(!template_branch_character(branch@[i]));
            return Some(TemplateBranchFault::Character);
        }
        if previous == '.' && ch == '.' {
            assert(i > 0 && !template_branch_pair(branch@[i-1],branch@[i]));
            return Some(TemplateBranchFault::Dots);
        }
        if previous == '@' && ch == '{' {
            assert(i > 0 && !template_branch_pair(branch@[i-1],branch@[i]));
            return Some(TemplateBranchFault::Reflog);
        }
        previous = ch;
        proof { i=i+1; }
    }
}

pub(crate) fn template_answer_branch<'a>(repository:&str, template:&str, branch:&'a str)
    -> (decision:Result<Option<&'a str>,&'static str>)
    ensures if template_repository_matches(repository,template) {
        decision == Ok::<Option<&str>,&str>(None)
    } else if repository@.len() > 0 && valid_template_branch(branch@) {
        decision == Ok::<Option<&str>,&str>(Some(branch))
    } else {
        decision matches Err(e) && e@ == "template answers require a bound repository and valid default branch"@
    },
{
    let same = same_template_repository(repository,template);
    let repository_present = !repository.is_empty();
    let branch_present = !branch.is_empty();
    let fault = if same || !repository_present { None } else { template_branch_fault(branch) };
    let project = template_update(
        same, repository_present, branch_present,
        matches!(fault,Some(TemplateBranchFault::Character)),
        matches!(fault,Some(TemplateBranchFault::Dots)),
        matches!(fault,Some(TemplateBranchFault::Reflog)),
    )?;
    if project { Ok(Some(branch)) } else { Ok(None) }
}

pub fn transport_environment(inherited:usize,inherited_set:usize,credentials:usize,credential_set:usize,
    bad_name:bool,bad_value:bool,missing:bool,overridden:bool,unmarked:bool) -> (valid:bool)
    ensures valid == (inherited == inherited_set && credentials == credential_set &&
        !bad_name && !bad_value && !missing && !overridden && !unmarked),
{
    inherited == inherited_set && credentials == credential_set &&
        !(bad_name || bad_value || missing || overridden || unmarked)
}

pub fn standalone_profile(full:bool,host_path:bool,same:bool) -> (ok:bool)
    ensures ok == (full && host_path && !same),
{
    full && host_path && !same
}

pub fn publication(event:&str,existing:bool,kept:bool,normal:bool,id:Option<u64>,
    repo:bool,owner:bool,sender:bool,reference:bool,default:bool) -> (ok:bool)
    ensures ok == (event@ == "push"@ && existing && kept && normal && id is Some && id.unwrap() > 0 &&
        repo && owner && sender && reference && default),
{
    if let Some(n) = id { event == "push" && existing && kept && normal && n > 0 &&
        repo && owner && sender && reference && default } else { false }
}

pub fn promotion_target<'a>(event:&str,same:bool,existing:bool,kept:bool,base_repo:bool,
    head_repo:bool,pushed:Option<&'a str>,base:Option<&'a str>) -> (target:Option<&'a str>)
    ensures target == if !same { None }
        else if event@ == "push"@ && existing && kept { pushed }
        else if event@ == "pull_request"@ && base_repo && head_repo { base }
        else { None },
{
    if !same { return None; }
    if event == "push" && existing && kept { return pushed; }
    if event == "pull_request" && base_repo && head_repo { return base; }
    None
}

pub fn promotion_source(event:&str,matched:bool) -> (ok:bool)
    ensures ok == (event@ == "push"@ || matched),
{
    event == "push" || matched
}

pub fn detector_output(template:bool,initial:bool,promotions:bool) -> (key:Option<&'static str>)
    ensures (key is Some) == (template || initial || promotions),
        key is Some ==> key.unwrap()@ == if template || initial { "standalone"@ } else { "promotion"@ },
{
    if template || initial { Some("standalone") } else if promotions { Some("promotion") } else { None }
}

pub fn baseline_artifact(unit:bool,commit:bool,branch:bool,run:u64,attempt:u64,artifact:u64,
    digest:bool,pinned:bool) -> (ok:bool)
    ensures ok == (unit && commit && branch && run > 0 && attempt > 0 && artifact > 0 && digest && pinned),
{
    unit && commit && branch && run != 0 && attempt != 0 && artifact != 0 && digest && pinned
}

pub fn retry_policy(attempts:u32,delay:u64,timeout:u64,unique:usize,statuses:&[u16]) -> (ok:bool)
    ensures ok == (1 <= attempts <= 10 && 1 <= delay <= 60 && delay < timeout && 0 < unique == statuses.len()
        && forall|i:int| 0 <= i < statuses.len() ==> 400 <= #[trigger] statuses@[i] <= 599),
{
    if attempts == 0 || attempts > 10 || delay == 0 || delay > 60 || delay >= timeout ||
        unique == 0 || unique != statuses.len() { return false; }
    let mut i = 0;
    while i < statuses.len()
        invariant i <= statuses.len(), forall|j:int| 0 <= j < i ==> 400 <= #[trigger] statuses@[j] <= 599,
        decreases statuses.len()-i,
    {
        if statuses[i] < 400 || statuses[i] > 599 { return false; }
        i += 1;
    }
    true
}

pub fn separate_upload(inside:bool,overlaps:bool) -> (ok:bool)
    ensures ok == (inside && !overlaps),
{
    inside && !overlaps
}


#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy))]
#[derive(PartialEq, Eq)]
pub(crate) enum UnitPolicyStep { Provider, Reusable, Cache, Shape, FullInputs, FullOutputs, Gate, Actions, Jobs, Transport, Retry, Collection }

pub(crate) fn unit_policy_order() -> (steps:[UnitPolicyStep;12])
    ensures steps@ == seq![UnitPolicyStep::Provider, UnitPolicyStep::Reusable, UnitPolicyStep::Cache, UnitPolicyStep::Shape, UnitPolicyStep::FullInputs, UnitPolicyStep::FullOutputs, UnitPolicyStep::Gate, UnitPolicyStep::Actions, UnitPolicyStep::Jobs, UnitPolicyStep::Transport, UnitPolicyStep::Retry, UnitPolicyStep::Collection],
{
    [UnitPolicyStep::Provider, UnitPolicyStep::Reusable, UnitPolicyStep::Cache, UnitPolicyStep::Shape, UnitPolicyStep::FullInputs, UnitPolicyStep::FullOutputs, UnitPolicyStep::Gate, UnitPolicyStep::Actions, UnitPolicyStep::Jobs, UnitPolicyStep::Transport, UnitPolicyStep::Retry, UnitPolicyStep::Collection]
}

pub(crate) fn artifact_path_policy<L: FnOnce(&str) -> Result<(),String>>(
    path: &str, lexical: L,
) -> (out:Result<(),String>)
    requires lexical.requires((path,)),
    ensures exists|r:Result<(),String>| #[trigger] lexical.ensures((path,),r) &&
        match r {
            Err(e) => out == Err::<(),String>(e),
            Ok(()) => if super::cache_action::path_part(path.spec_bytes(),0,
                ".chrono-harness/state/".spec_bytes()) { out is Ok }
            else { out matches Err(e) &&
                e@ == "unit reports and collection manifests must reside in .chrono-harness/state/"@ },
        },
{
    let checked = lexical(path);
    assert(lexical.ensures((path,),checked));
    checked?;
    if super::cache_action::has_part(path.as_bytes(),0,".chrono-harness/state/".as_bytes()) {
        Ok(())
    } else {
        Err("unit reports and collection manifests must reside in .chrono-harness/state/".to_owned())
    }
}

pub(crate) fn render_source(path: &str) -> (out:Result<(), &'static str>)
    ensures out == if super::cache_action::path_part(path.spec_bytes(),0,".chrono-harness/ci/".spec_bytes()) {
        Ok(())
    } else { Err("unit source must belong to host CI configuration") },
{
    if super::cache_action::has_part(path.as_bytes(),0,".chrono-harness/ci/".as_bytes()) { Ok(()) }
    else { Err("unit source must belong to host CI configuration") }
}

pub(crate) open spec fn owner_repository(name: Seq<char>) -> bool {
    exists|i:int| 0<i<name.len()-1 && name[i]=='/' &&
        (forall|j:int| 0<=j<name.len() && j!=i ==> (#[trigger] name[j])!='/')
}

pub(crate) fn answers_repository(name: &str) -> (out:Result<(), &'static str>)
    ensures out.is_ok() == owner_repository(name@),
        out is Err ==> out == Err::<(),&str>("template branch binding requires the template owner/repository"),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = name.chars();
    let mut slash = false;
    let mut component = false;
    let ghost mut i = 0int;
    let ghost mut separator = -1int;
    loop
        invariant 0 <= i <= name@.len(), chars.remaining() == name@.skip(i),
            slash == (separator>=0), -1<=separator<i,
            slash ==> (0<separator && name@[separator]=='/'),
            component == (i>separator+1),
            forall|j:int| 0<=j<i && j!=separator ==> (#[trigger] name@[j])!='/',
        decreases name@.len()-i,
    {
        let error = "template branch binding requires the template owner/repository";
        let Some(ch) = chars.next() else {
            if slash && component { assert(owner_repository(name@)); return Ok(()); }
            assert(!owner_repository(name@));
            return Err(error);
        };
        proof { assert(ch == name@[i]); name@.lemma_seq_skip_skip(i); }
        if ch == '/' {
            if slash || !component {
                assert(!owner_repository(name@));
                return Err(error);
            }
            slash = true;
            component = false;
            proof { separator = i; }
        } else {
            component = true;
        }
        proof { i=i+1; }
    }
}

pub(crate) fn separate_output<O: FnOnce()->bool>(
    inside:bool, overlaps:O, error:&'static str,
) -> (out:Result<(), &'static str>)
    requires inside ==> overlaps.requires(()),
    ensures if !inside { out == Err::<(),&str>(error) }
        else { out.is_ok() && overlaps.ensures((),false)
            || out == Err::<(),&str>(error) && overlaps.ensures((),true) },
{
    if !inside { return Err(error); }
    let collision = overlaps();
    assert(overlaps.ensures((),collision));
    if collision { Err(error) } else { Ok(()) }
}

pub(crate) fn standalone_report_admission<U,I,O>(schema:&str, units:U, inside:I, overlaps:O)
    -> (out:Result<(), &'static str>)
    where U:FnOnce()->bool, I:FnOnce()->bool, O:FnOnce()->bool,
    requires
        schema@=="chrono-ci-check/v3"@ ==> units.requires(()),
        schema@=="chrono-ci-check/v3"@ && units.ensures((),true) ==> inside.requires(()),
        schema@=="chrono-ci-check/v3"@ && units.ensures((),true) && inside.ensures((),true) ==> overlaps.requires(()),
    ensures
        out is Err ==> out == Err::<(),&str>("standalone branch inventory requires declared scoped units and an uploaded report"),
        if schema@!="chrono-ci-check/v3"@ { out is Err }
        else {
            out is Err && (units.ensures((),false) || units.ensures((),true) &&
                (inside.ensures((),false) || inside.ensures((),true) && overlaps.ensures((),true)))
            || out is Ok && units.ensures((),true) && inside.ensures((),true) && overlaps.ensures((),false)
        },
{
    let error = "standalone branch inventory requires declared scoped units and an uploaded report";
    if !str::eq(schema,"chrono-ci-check/v3") { return Err(error); }
    let registered = units();
    assert(units.ensures((),registered));
    if !registered { return Err(error); }
    let admitted = inside();
    assert(inside.ensures((),admitted));
    separate_output(admitted,overlaps,error)
}

pub(crate) fn profile_key_match(equal:bool) -> (out:Result<(), &'static str>)
    ensures out == if equal { Ok(()) } else { Err("workflow units differ from check profile assignments") },
{
    if equal { Ok(()) } else { Err("workflow units differ from check profile assignments") }
}

pub(crate) fn profile_report_owner<L,I,O>(path:&str, lexical:L, inside:I, overlaps:O)
    -> (out:Result<(),String>)
    where L:FnOnce(&str)->Result<(),String>, I:FnOnce()->bool, O:FnOnce()->bool,
    requires lexical.requires((path,)),
        lexical.ensures((path,),Ok(())) ==> inside.requires(()),
        lexical.ensures((path,),Ok(())) && inside.ensures((),true) ==> overlaps.requires(()),
    ensures
        (out matches Err(e) && lexical.ensures((path,),Err(e))) ||
        lexical.ensures((path,),Ok(())) &&
          (out is Ok && inside.ensures((),true) && overlaps.ensures((),false) ||
           (out matches Err(e) && e@ == "unit report must be uploaded and separate from context"@) &&
             (inside.ensures((),false) || inside.ensures((),true) && overlaps.ensures((),true))),
{
    let checked = lexical(path);
    assert(lexical.ensures((path,),checked));
    checked?;
    let admitted = inside();
    assert(inside.ensures((),admitted));
    match separate_output(admitted,overlaps,"unit report must be uploaded and separate from context") {
        Ok(()) => Ok(()),
        Err(e) => Err(e.to_owned()),
    }
}

pub(crate) fn unique_unit_context<C:FnOnce()->bool>(name:bool, context:C) -> (out:Result<(), &'static str>)
    requires name ==> context.requires(()),
    ensures
        if name {
            out.is_ok() && context.ensures((),true) ||
            out==Err::<(),&str>("unit job name/context collision") && context.ensures((),false)
        } else { out==Err::<(),&str>("unit job name/context collision") },
{
    let error="unit job name/context collision";
    if !name { return Err(error); }
    let fresh=context();
    assert(context.ensures((),fresh));
    if fresh { Ok(()) } else { Err(error) }
}

pub(crate) fn collection_output_owner<F:FnOnce()->bool>(path: &str, artifact: &str, insert:F)
    -> (out:Result<(), &'static str>)
    requires super::cache_action::path_part(path.spec_bytes(),0,artifact.spec_bytes()) ==> insert.requires(()),
    ensures if super::cache_action::path_part(path.spec_bytes(),0,artifact.spec_bytes()) {
        out.is_ok() && insert.ensures((),true) ||
        out==Err::<(),&str>("collection output collision or outside uploaded artifact directory") && insert.ensures((),false)
    } else { out==Err::<(),&str>("collection output collision or outside uploaded artifact directory") },
{
    let error="collection output collision or outside uploaded artifact directory";
    if !super::cache_action::has_part(path.as_bytes(),0,artifact.as_bytes()) { return Err(error); }
    let fresh=insert();
    assert(insert.ensures((),fresh));
    if fresh { Ok(()) } else { Err(error) }
}

pub(crate) open spec fn filter_escape(ch:char) -> bool {
    ch=='!' || ch=='+' || ch==']'
}

pub(crate) open spec fn template_literal(text:Seq<char>, n:int) -> Seq<char>
    decreases n,
{
    if n<=0 { Seq::empty() }
    else {
        let ch=text[n-1];
        let prior=template_literal(text,n-1);
        if filter_escape(ch) { prior.push('\\').push(ch) } else { prior.push(ch) }
    }
}

pub(crate) fn escape_template_branch(branch:&str) -> (out:String)
    ensures out@ == template_literal(branch@,branch@.len() as int),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let mut chars = branch.chars();
    let mut out = String::new();
    let ghost mut i=0int;
    loop
        invariant 0<=i<=branch@.len(), chars.remaining()==branch@.skip(i),
            out@==template_literal(branch@,i),
        decreases branch@.len()-i,
    {
        let Some(ch)=chars.next() else { return out; };
        if matches!(ch,'!'|'+'|']') { out.push('\\'); }
        out.push(ch);
        proof {
            assert(ch==branch@[i]);
            reveal_with_fuel(template_literal,2);
            assert(out@ =~= template_literal(branch@,i+1));
            branch@.lemma_seq_skip_skip(i);
            i=i+1;
        }
    }
}

pub(crate) open spec fn branch_entry(branch:Seq<char>, literal:Seq<char>) -> Seq<char> {
    if branch==":default"@ { literal } else { branch }
}

pub(crate) open spec fn first_branches(items:Seq<String>, literal:Seq<char>, n:int) -> Seq<Seq<char>>
    decreases n,
{
    if n<=0 { Seq::empty() }
    else {
        let first=first_branches(items,literal,n-1);
        let entry=branch_entry(items[n-1]@,literal);
        if first.contains(entry) { first } else { first.push(entry) }
    }
}

fn contains_branch(items:&[String], name:&str) -> (found:bool)
    ensures found == items@.map_values(|s:String| s@).contains(name@),
{
    let mut i=0;
    while i<items.len()
        invariant i<=items.len(), forall|j:int| 0<=j<i ==> (#[trigger] items@[j])@!=name@,
        decreases items.len()-i,
    {
        if str::eq(items[i].as_str(), name) {
            assert(items@.map_values(|s:String| s@)[i as int] == name@);
            return true;
        }
        i+=1;
    }
    let ghost values=items@.map_values(|s:String| s@);
    assert forall|j:int| 0<=j<items.len() implies #[trigger] values[j]!=name@ by {
        assert(items@[j]@!=name@);
    }
    false
}

pub(crate) fn project_template_branches(items:&mut Vec<String>, literal:&str)
    ensures final(items)@.map_values(|s:String| s@) == if super::single_projection::event_default(old(items)@) {
        first_branches(old(items)@,literal@,old(items)@.len() as int)
    } else { old(items)@.map_values(|s:String| s@) },
{
    if !uses_event_default(items.as_slice()) { return; }
    let mut out:Vec<String>=Vec::new();
    let mut i=0;
    while i<items.len()
        invariant i<=items.len(), items@==old(items)@,
            out@.map_values(|s:String| s@)==first_branches(items@,literal@,i as int),
        decreases items.len()-i,
    {
        let branch=items[i].as_str();
        let entry=if str::eq(branch,":default") { literal } else { branch };
        let ghost before=out@.map_values(|s:String| s@);
        assert(entry@==branch_entry(items@[i as int]@,literal@));
        if !contains_branch(out.as_slice(),entry) {
            let ghost entries=out@;
            out.push(entry.to_owned());
            assert(out@.map_values(|s:String| s@) =~= entries.map_values(|s:String| s@).push(entry@));
        }
        assert(out@.map_values(|s:String| s@)==first_branches(items@,literal@,i+1)) by {
            reveal_with_fuel(first_branches,2);
        }
        i+=1;
    }
    *items=out;
}

fn load_render_input<S,I,F:FnOnce(S,I)->Result<S,String>>(
    state:Result<S,String>, input:Option<I>, read:F,
) -> (out:Result<S,String>)
    requires forall|s:S,i:I| state==Ok(s) && input==Some(i) ==> #[trigger] read.requires((s,i)),
    ensures match state {
        Err(e) => out==Err::<S,String>(e),
        Ok(s) => match input {
            Some(i) => read.ensures((s,i),out),
            None => out==Ok::<S,String>(s),
        },
    },
{
    let ready = state?;
    match input {
        Some(input) => read(ready,input),
        None => Ok(ready),
    }
}

pub(crate) fn load_render_inputs<S,A,L,F,G>(
    state:S, answers:Option<A>, lock:Option<L>, read_answers:F, read_lock:G,
) -> (out:Result<S,String>)
    where F:FnOnce(S,A)->Result<S,String>, G:FnOnce(S,L)->Result<S,String>,
    requires
        forall|a:A| answers == Some(a) ==> #[trigger] read_answers.requires((state,a)),
        forall|s:S,l:L| lock == Some(l) && (match answers {
            Some(a) => read_answers.ensures((state,a),Ok::<S,String>(s)),
            None => s == state,
        }) ==> #[trigger] read_lock.requires((s,l)),
    ensures
        (answers is Some && out is Err && read_answers.ensures((state,answers.unwrap()),out))
        || (exists|s:S| #![auto]
            (answers is Some && read_answers.ensures((state,answers.unwrap()),Ok::<S,String>(s))
                || answers is None && s == state)
            && (lock is Some && read_lock.ensures((s,lock.unwrap()),out)
                || lock is None && out == Ok::<S,String>(s))),
{
    let answers_result = load_render_input(Ok(state),answers,read_answers);
    let projected = answers_result?;
    assert(answers is Some &&
        read_answers.ensures((state,answers.unwrap()),Ok::<S,String>(projected))
        || answers is None && projected == state);
    let result = load_render_input(Ok(projected),lock,read_lock);
    assert(lock is Some && read_lock.ensures((projected,lock.unwrap()),result)
        || lock is None && result == Ok::<S,String>(projected));
    result
}

/// The decoded provider routes to exactly one profile protocol after an
/// optional standalone profile has been admitted.
pub(crate) fn resolve_profile<'a,T,S,F,C>(
    standalone: Option<&'a str>, full: bool, profile: &'a str,
    check_standalone:S, read_full:F, read_scoped:C,
) -> (out: Result<T,String>)
    where S:FnOnce(&'a str)->Result<(),String>, F:FnOnce(&'a str)->Result<T,String>,
        C:FnOnce(&'a str)->Result<T,String>,
    requires forall|p:&str| standalone==Some(p) ==> #[trigger] check_standalone.requires((p,)),
        full ==> read_full.requires((profile,)),
        !full ==> read_scoped.requires((profile,)),
    ensures
        (out matches Err(e) && standalone is Some && check_standalone.ensures((standalone.unwrap(),),Err(e))) ||
        (standalone is None || check_standalone.ensures((standalone.unwrap(),),Ok(()))) &&
            (if full { read_full.ensures((profile,),out) } else { read_scoped.ensures((profile,),out) }),
{
    if let Some(path) = standalone {
        let observed = check_standalone(path);
        assert(check_standalone.ensures((path,),observed));
        observed?;
    }
    if full { read_full(profile) } else { read_scoped(profile) }
}

/// Validate the runner spelling first. Only a nonempty parent is inspected:
/// the executable itself may link to a package manager installation.
pub(crate) fn checked_runner<'a,P,F:FnOnce(&'a str)->Result<P,String>>(
    runner:&'a str, lexical:Result<(),String>, parent:Option<&'a str>, inspect:F,
) -> (out:Result<&'a str,String>)
    requires forall|p:&str| lexical is Ok && parent == Some(p) && p@.len() > 0
        ==> #[trigger] inspect.requires((p,)),
    ensures match lexical {
        Err(e) => out == Err::<&str,String>(e),
        Ok(()) => match parent {
            Some(p) if p@.len() > 0 => exists|r:Result<P,String>| #[trigger] inspect.ensures((p,),r)
                && out == match r { Ok(_) => Ok(runner), Err(e) => Err(e) },
            _ => out == Ok::<&str,String>(runner),
        },
    },
{
    if let Err(e) = lexical { return Err(e); }
    if let Some(p) = parent {
        if !p.is_empty() {
            let result = inspect(p);
            assert(inspect.ensures((p,),result));
            if let Err(e) = result { return Err(e); }
        }
    }
    Ok(runner)
}

pub fn overlaps(a_parent:bool,b_parent:bool) -> (hit:bool)
    ensures hit == (a_parent || b_parent),
{
    a_parent || b_parent
}

pub fn workflow_path<'a>(reusable:Option<&'a str>,direct:&'a str) -> (selected:&'a str)
    ensures selected == match reusable { Some(path) => path,None => direct },
{
    match reusable { Some(path) => path,None => direct }
}

/// GitHub prefixes displayed job names in a reusable workflow with the caller job.
pub(crate) fn displayed_job(caller: Option<&str>, name: &str) -> (out: String)
    ensures out@ == match caller {
        Some(job) => job@ + " / "@ + name@,
        None => name@,
    },
{
    match caller {
        Some(job) => {
            let mut out = job.to_owned();
            out.push_str(" / ");
            out.push_str(name);
            out
        },
        None => name.to_owned(),
    }
}

pub fn valid_id(s:&str) -> (ok:bool)
    ensures ok == (s.spec_bytes().len() > 0 && forall|i:int| 0 <= i < s.spec_bytes().len()
        ==> identifier_byte(#[trigger] s.spec_bytes()[i],false)),
{
    identifier(s.as_bytes(),false)
}

pub fn lock_selected(path: Option<&str>, checkout: &str, upload: &str) -> (result: Result<bool, &'static str>)
    ensures
        result == Ok::<bool, &str>(false) <==> path.is_none(),
        result == Ok::<bool, &str>(true) <==> path.is_some() && path.unwrap()@ == ".github/workflows/actions.lock"@
                    && checkout@.len() == 0 && upload@.len() == 0,
{
    match path {
        None => Ok(false),
        Some(p) => {
            if str::eq(p, ".github/workflows/actions.lock") && checkout.is_empty() && upload.is_empty() {
                Ok(true)
            } else {
                Err("actions_lock requires the GitHub workflow lockfile as the sole checkout/upload source")
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::files::file_identity;
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeSet;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize),
    serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields))]
pub enum Scope {
    Unit { unit: String },
    Collect { manifest: String },
}

/// The manifest belongs to the configured collector, never to the command line.
pub(crate) enum RequestScope<'a> { All, Unit(&'a str), Collect }

impl RequestScope<'_> {
    pub(crate) fn argv(self) -> (args:Vec<String>)
        ensures match self {
            Self::All => args@.len() == 0,
            Self::Unit(unit) => args@.len() == 2 && args@[0]@ == "--unit"@ && args@[1]@ == unit@,
            Self::Collect => args@.len() == 1 && args@[0]@ == "--collect"@,
        },
    {
        let mut args = Vec::new();
        match self {
            Self::All => {},
            Self::Unit(unit) => {
                args.push("--unit".to_owned());
                args.push(unit.to_owned());
            },
            Self::Collect => args.push("--collect".to_owned()),
        }
        args
    }
}

impl Scope {
    pub(crate) fn for_job(unit:Option<&str>, gather:&Gather) -> (out:Scope)
        ensures match unit {
            Some(id) => out matches Self::Unit{unit:name} && name@ == id@,
            None => out matches Self::Collect{manifest:path} && path@ == gather.manifest_path@,
        },
    {
        match unit {
            Some(id) => Self::Unit { unit:id.to_owned() },
            None => Self::Collect { manifest:gather.manifest_path.clone() },
        }
    }

    pub(crate) fn request(scope:&Option<Self>) -> (request:RequestScope<'_>)
        ensures match scope {
            None => request is All,
            Some(Self::Unit{unit}) => request matches RequestScope::Unit(name) && name@ == unit@,
            Some(Self::Collect{..}) => request is Collect,
        },
    {
        match scope {
            None => RequestScope::All,
            Some(Self::Unit{unit}) => RequestScope::Unit(unit.as_str()),
            Some(Self::Collect{..}) => RequestScope::Collect,
        }
    }

    pub(crate) fn short_argv(scope:&Option<Self>) -> (args:Vec<String>)
        ensures match scope {
            None => args@.len() == 0,
            Some(Self::Unit{unit}) => args@.len() == 2 && args@[0]@ == "--unit"@ && args@[1]@ == unit@,
            Some(Self::Collect{..}) => args@.len() == 1 && args@[0]@ == "--collect"@,
        },
    {
        Self::request(scope).argv()
    }

    pub(crate) fn runner_argv(runner: &str, scope: &Option<Self>) -> (args: Vec<String>)
        ensures args@.len() >= 2 && args@[0]@ == runner@ && args@[1]@ == "check"@,
            match scope {
                None => args@.len() == 2,
                Some(Self::Unit{unit}) => args@.len() == 4 && args@[2]@ == "--unit"@ && args@[3]@ == unit@,
                Some(Self::Collect{..}) => args@.len() == 3 && args@[2]@ == "--collect"@,
            },
    {
        let mut args = vec![runner.to_owned(), "check".to_owned()];
        let mut more = Self::short_argv(scope);
        args.append(&mut more);
        args
    }
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Unit {
    pub tests: Vec<String>,
    pub report_path: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d6b21cc36b4a37643d0e22e3b0dbf6dd7c9506be86b740db9348814e08b45baa Renders the invalid unit spelling on valid_id failure.
pub(crate) fn id(s: &str) -> Result<(), String> {
    valid_id(s)
        .then_some(())
        .ok_or_else(|| format!("invalid CI unit ID: {s:?}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 77b894bf4e1c98521bf88a95a25849f63090ccfa08f2dc50cf1601365da87d5a Applies the lexical and host state prefix checks to the artifact path.
pub(crate) fn artifact_path(path: &str) -> Result<(), String> {
    artifact_path_policy(path, relative_path)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary bfa4b35a96e794686f0f6abdd0b5ce9eed60a83df44ec4489affa2e5aa2f65cb Supplies platform path-component prefix observations to overlaps.
pub(crate) fn path_overlap(a: &str, b: &str) -> bool {
    let (a, b) = (Path::new(a), Path::new(b));
    overlaps(a.starts_with(b), b.starts_with(a))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum BranchSource {
    GithubBranchPublication,
    GithubFixedHeadPublication,
}

/// Locate the configured runner, including a file linked to the host's package manager.
/// Parent directories are part of the host checkout and must be real directories.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4b662eb9654f539f1bb763d5147f4cbbfa1d1b75c09ff5c7bfb783e61fe5c261 Supplies the native parent and filesystem inspection to checked_runner and joins the accepted spelling to the host root.
pub(crate) fn installed_runner_path(root: &Path, runner: &str) -> Result<PathBuf, String> {
    let checked = checked_runner(
        runner,
        crate::files::relative_path(runner),
        Path::new(runner).parent().and_then(Path::to_str),
        |parent| no_symlink_parents(root, parent),
    )?;
    Ok(root.join(checked))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f1bd366dd63f18957d2b13c3f0c4fc667f25bc112939eb279b9afe528f0d47a7 Obtains the SHA-256 of the resolved runner from file_identity.
pub fn installed_runner_sha256(root: &Path, runner: &str) -> Result<String, String> {
    Ok(file_identity(&installed_runner_path(root, runner)?)?.0)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FullContexts {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub worktree_origin: Option<NativeOriginInputs>,
    pub collection: String,
    pub units: BTreeMap<String, String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeOriginInputs {
    /// Explicit host selection for the origin of GitHub integration rounds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<BranchSource>,
    pub retained_inputs: String,
    /// A protected push may supply its measured candidate inputs for a later toolchain migration.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub baseline_unit_originals: BTreeMap<String, BaselineUnitOriginal>,
    pub integration_evidence: Option<String>,
    /// Registered GitHub identities for the first publication on a generated repository.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub initial_publication: Option<InitialPublication>,
    /// Stable target -> development source for verified repository promotions.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub promotions: BTreeMap<String, String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineUnitOriginal {
    pub commit: String,
    pub branch: String,
    pub run: u64,
    pub attempt: u64,
    pub artifact_id: u64,
    pub archive_sha256: String,
    pub download_action: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub protected_registration: Option<ProtectedBaselineRegistration>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detector_artifact: Option<BaselineDetectorArtifact>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BaselineDetectorArtifact {
    pub artifact_id: u64,
    pub archive_sha256: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ProtectedBaselineRegistration {
    pub branch: String,
    pub commit: String,
    pub path: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct InitialPublication {
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    )]
    pub registration_path: Option<String>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    )]
    pub correction_path: Option<String>,
    pub owner_id: u64,
    pub template_id: u64,
    pub actor_id: u64,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 207677bcacb77f56d67579b75fc0abe74fd44c36d630a32173fd7df8e9e64673 Deserializes an explicit full context configuration.
fn full_contexts_present<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<Option<FullContexts>, D::Error> {
    FullContexts::deserialize(d).map(Some)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reusable_caller: Option<ReusableCaller>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub template_branch_binding: Option<TemplateBranchBinding>,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    )]
    pub actions_lock: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requirements_program: Option<String>,
    /// Scoped profile for a branch creation or a manually supplied commit range.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    )]
    pub standalone_profile: Option<String>,
    /// Compare a generated GitHub root with the checked commit of its source template.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub generated_template_baseline: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub persistent_cache: Option<super::cache::Config>,
    pub job_gating: super::gating::Config,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "full_contexts_present"
    )]
    pub full_contexts: Option<FullContexts>,
    pub schema: String,
    pub collection: super::Config,
    pub units: BTreeMap<String, Workflow>,
    pub gather: Gather,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TemplateBranchBinding {
    pub answers: String,
    pub template_repository: String,
}

#[cfg(not(verus_keep_ghost))]
impl TemplateBranchBinding {
    // verus-boundary f939cfe333e6464d5f99c722fc7c6ce44d8ca40bc1eba715308f077545948bc4 Decodes YAML and passes the answer fields to template_answer_branch. Projects only its selected branch.
    fn project(&self, config: &mut super::Config, bytes: &[u8]) -> Result<(), String> {
        #[derive(Deserialize)]
        struct Answers {
            repository: String,
            dev_branch: String,
        }
        let answers: Answers = serde_yaml_ng::from_slice(bytes)
            .map_err(|error| format!("{}: {error}", self.answers))?;
        let Some(branch) = template_answer_branch(
            &answers.repository,
            &self.template_repository,
            &answers.dev_branch,
        )?
        else {
            return Ok(());
        };
        // Git ref names can contain literal Actions filter operators such as '+' and '!'.
        let literal = escape_template_branch(branch);
        project_template_branches(&mut config.push_branches, &literal);
        project_template_branches(&mut config.pull_request_branches, &literal);
        Ok(())
    }
}

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct Workflow {
    /// Fixed host configuration selected by a unit running on a different platform.
    #[cfg_attr(not(verus_keep_ghost), serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "super::string_present"
    ))]
    pub judge_config: Option<String>,
    pub name: String,
    pub runs_on: String,
    pub timeout_minutes: u32,
    pub bootstrap: Vec<String>,
    pub context_path: String,
    pub artifact_directory: String,
}

/// Only these six fields may change in a clone of the collection policy.
pub(crate) fn apply_workflow(
    units:&BTreeMap<String,Workflow>, unit:Option<&str>,
    name:&mut String, runs_on:&mut String, timeout:&mut u32, bootstrap:&mut Vec<String>,
    context:&mut String, directory:&mut String,
) -> (out:Result<(),String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(units),
        vstd::std_specs::btree::borrowed_key_ordering_matches::<String,str>(),
        vstd::laws_cmp::obeys_cmp::<&str>(),
    ensures
        match unit {
            None => out is Ok,
            Some(id) => match out {
                Err(e) => !super::selected_jobs::key_texts(units@).contains(id@)
                    && e@ == "unregistered workflow unit"@,
                Ok(()) => exists|k:String| #[trigger] units@.contains_key(k) && k@ == id@ && {
                    let row = units@[k];
                    &&& final(name)@ == row.name@
                    &&& final(runs_on)@ == row.runs_on@
                    &&& *final(timeout) == row.timeout_minutes
                    &&& final(bootstrap).deep_view() == row.bootstrap.deep_view()
                    &&& final(context)@ == row.context_path@
                    &&& final(directory)@ == row.artifact_directory@
                },
            },
        },
        unit is None || out is Err ==> {
            &&& *final(name) == *old(name)
            &&& *final(runs_on) == *old(runs_on)
            &&& *final(timeout) == *old(timeout)
            &&& *final(bootstrap) == *old(bootstrap)
            &&& *final(context) == *old(context)
            &&& *final(directory) == *old(directory)
        },
{
    broadcast use vstd::std_specs::borrow::group_borrow_axioms;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<&str>());
    }
    let Some(id) = unit else { return Ok(()); };
    proof {
        use vstd::std_specs::borrow::BorrowSpec;
        assert forall|k:String| #[trigger] units@.contains_key(k) implies
            (id.cmp_spec(<String as BorrowSpec<str>>::borrow_spec(&k)) is Equal <==> k@ == id@) by {
            let s = <String as BorrowSpec<str>>::borrow_spec(&k);
            assert(s@ == k@);
            assert((&id).cmp_spec(&s) is Equal <==> s@ == id@);
            assert((&id).cmp_spec(&s) == id.cmp_spec(s));
        }
    }
    let Some(row) = units.get(id) else {
        return Err("unregistered workflow unit".to_owned());
    };
    assert(exists|k:String| #[trigger] units@.contains_key(k) && k@ == id@ && units@[k] == *row);
    *name = row.name.clone();
    *runs_on = row.runs_on.clone();
    *timeout = row.timeout_minutes;
    *bootstrap = row.bootstrap.clone();
    assert(bootstrap.deep_view() =~= row.bootstrap.deep_view());
    *context = row.context_path.clone();
    *directory = row.artifact_directory.clone();
    Ok(())
}
}

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct DownloadRetry {
    pub max_attempts: u32,
    pub delay_seconds: u64,
    pub http_statuses: Vec<u16>,
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 29762f21870d6ad839ad77c7755ee1f1720fc77106b91836f0032a39ce8195c4 Decodes the explicit download retry configuration.
fn download_retry_present<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<Option<DownloadRetry>, D::Error> {
    DownloadRetry::deserialize(d).map(Some)
}

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize), serde(deny_unknown_fields))]
pub struct Gather {
    pub program: String,
    pub inherit_environment: Vec<String>,
    pub credential_environment: Vec<String>,
    pub environment: BTreeMap<String, String>,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
    pub manifest_path: String,
    pub download_directory: String,
    pub report_path: String,
    #[cfg_attr(not(verus_keep_ghost), serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "download_retry_present"
    ))]
    pub download_retry: Option<DownloadRetry>,
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReusableCaller {
    pub workflow: String,
    pub job: String,
}

#[cfg(not(verus_keep_ghost))]
impl Config {
    // verus-boundary 6635e46678ef304274d9d31dcf444b731d66db0e4c1866173b90364a7cc3eb40 Reads promotion registration presence from the optional native worktree origin.
    pub(crate) fn has_promotions(&self) -> bool {
        self.full_contexts
            .as_ref()
            .and_then(|ctx| ctx.worktree_origin.as_ref())
            .is_some_and(|origin| !origin.promotions.is_empty())
    }
    // verus-boundary ba1780d770030d0605dca22dfbdde210a7cea0b9ce16775d3172fe98080693ed Borrows the optional publication setting from the decoded worktree origin.
    pub(crate) fn initial_publication(&self) -> Option<&InitialPublication> {
        self.full_contexts
            .as_ref()?
            .worktree_origin
            .as_ref()?
            .initial_publication
            .as_ref()
    }

    // verus-boundary b1563302ccd36970b042184b8425759608cb00ea36fa66b9fb94bd703e2846a1 Projects push JSON and the bound GitHub IDs into publication.
    pub fn initial_publication_event(
        &self,
        event: &str,
        payload: &Value,
        repository: &str,
    ) -> Option<&InitialPublication> {
        let policy = self.initial_publication()?;
        let reference = &self.collection.branch_creation_base_ref;
        let repo = &payload["repository"];
        publication(
            event,
            payload["created"] == false,
            payload["deleted"] == false,
            payload["forced"] == false,
            repo["id"].as_u64(),
            repo["full_name"] == repository,
            repo["owner"]["id"] == policy.owner_id,
            payload["sender"]["id"] == policy.actor_id,
            payload["ref"] == *reference,
            reference
                .strip_prefix("refs/heads/")
                .is_some_and(|branch| repo["default_branch"] == branch),
        )
        .then_some(policy)
    }

    // verus-boundary c8cbbfb1ba025fce6f356ad346151d21f9949da219f713385b13f89f4349be46 Borrows registered sources for the detector_output selection.
    pub(crate) fn standalone_detection_output(&self) -> Option<&'static str> {
        detector_output(
            self.generated_template_baseline,
            self.initial_publication().is_some(),
            self.has_promotions(),
        )
    }

    // verus-boundary 64690a736891ff56c7c7664495301c0df4ec988cf7c8ce57547bdc0a2138b080 Looks up the promotion_target in configured branch pairs and checks promotion_source.
    pub fn promotion_branches<'a>(
        &'a self,
        event: &str,
        payload: &Value,
        repository: &str,
    ) -> Option<(&'a str, &'a str)> {
        let branches = &self
            .full_contexts
            .as_ref()?
            .worktree_origin
            .as_ref()?
            .promotions;
        let pr = &payload["pull_request"];
        let target = promotion_target(
            event,
            payload["repository"]["full_name"] == repository,
            payload["created"] == false,
            payload["deleted"] == false,
            pr["base"]["repo"]["full_name"] == repository,
            pr["head"]["repo"]["full_name"] == repository,
            payload["ref"]
                .as_str()
                .and_then(|s| s.strip_prefix("refs/heads/")),
            pr["base"]["ref"].as_str(),
        )?;
        let (target, source) = branches.get_key_value(target)?;
        promotion_source(event, pr["head"]["ref"] == source.as_str()).then_some((target, source))
    }
    // verus-boundary 23892f70db1ffd0362c4aef56475bc36c3248ecf431c0e12ea40ed8e65382e3c Reads the registered unit original for the exact base selected by text_is.
    pub(crate) fn baseline_unit_original(
        &self,
        unit: &str,
        base: Option<&str>,
    ) -> Option<&BaselineUnitOriginal> {
        self.full_contexts
            .as_ref()?
            .worktree_origin
            .as_ref()?
            .baseline_unit_originals
            .get(unit)
            .filter(|source| crate::verified_literals::text_is(base, &source.commit))
    }

    // verus-boundary 3ce4e1d3232dc9d2e137db9df338b678a566f26a8b5273cc1ee0d37cbcff254b Chooses a borrowed caller or collection path using workflow_path.
    pub fn run_workflow(&self) -> &str {
        workflow_path(
            self.reusable_caller
                .as_ref()
                .map(|caller| caller.workflow.as_str()),
            &self.collection.workflow_path,
        )
    }

    // verus-boundary 3974bf72a59b878769f41f0f7e5b98069b2c2aae4129efd902f90a9802bcdad7 Borrow the caller job from the decoded configuration for displayed_job.
    pub fn run_job_name(&self, name: &str) -> String {
        displayed_job(
            self.reusable_caller
                .as_ref()
                .map(|caller| caller.job.as_str()),
            name,
        )
    }

    // verus-boundary 17ee0b9c1a2a43525fe917407705d417e82193fdcd828da4e8d4af2b201e4ebf Supplies the decoded unit table and writable fields of the native collection clone to apply_workflow.
    pub fn workflow(&self, unit: Option<&str>) -> Result<super::Config, String> {
        let mut c = self.collection.clone();
        apply_workflow(
            &self.units,
            unit,
            &mut c.name,
            &mut c.runs_on,
            &mut c.timeout_minutes,
            &mut c.bootstrap,
            &mut c.context_path,
            &mut c.artifact_directory,
        )?;
        Ok(c)
    }

    // verus-boundary 777fc5ee216e55641fbbd57b54f04630a5c2dd6604a26ead25925de90cd3b8ef Borrows the decoded gather configuration for Scope::for_job.
    pub fn scope(&self, unit: Option<&str>) -> Scope {
        Scope::for_job(unit, &self.gather)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c836c1b68a3f9bd30cf8097704306b5b62cc49ee816d43663649d7fb070c14db Maps host paths, credentials, protected unit originals and retry configuration to standalone_profile, baseline_artifact, transport_environment and retry_policy.
pub fn validate(c: &Config) -> Result<(), String> {
    let steps = unit_policy_order();
    crate::verified_literals::visit(BTreeSet::new(), steps.len(), |mut contexts, i| {
        match steps[i] {
            UnitPolicyStep::Provider => {
            if c.collection.selected_preparation.is_some() {
                return Err("selected preparation requires a single check provider".into());
            }
            if c.generated_template_baseline && c.standalone_profile.is_none() {
                return Err("generated template comparison requires a standalone profile".into());
            }
            if let Some(path) = &c.standalone_profile {
                relative_path(path)?;
                if !standalone_profile(
                    c.schema == FULL_SCHEMA,
                    path.starts_with(".chrono-harness/ci/"),
                    path == &c.collection.check_config,
                ) {
                    return Err(
                        "standalone profile must name a separate scoped CI policy for full units".into(),
                    );
                }
            }
            }
            UnitPolicyStep::Reusable => {
            if c.collection.workflow_call_only != c.reusable_caller.is_some() {
                return Err(
                    "unit workflow_call_only and reusable_caller must be configured together".into(),
                );
            }
            if let Some(caller) = &c.reusable_caller {
                relative_path(&caller.workflow)?;
                let file = Path::new(&caller.workflow);
                if file.parent() != Some(Path::new(".github/workflows"))
                    || !matches!(
                        file.extension().and_then(|ext| ext.to_str()),
                        Some("yml" | "yaml")
                    )
                    || caller.workflow == c.collection.workflow_path
                    || caller.job.trim().is_empty()
                    || caller.job.chars().any(char::is_control)
                {
                    return Err(
                        "reusable_caller requires a distinct workflow path and its displayed job name"
                            .into(),
                    );
                }
            }
            }
            UnitPolicyStep::Cache => {
            if let Some(cache) = &c.persistent_cache {
                let mut jobs: BTreeSet<_> = c.units.keys().map(|id| super::gating::job_id(id)).collect();
                jobs.insert("aggregate".into());
                jobs.insert("detect".into());
                super::cache::validate(cache, &jobs)?;
            }
            }
            UnitPolicyStep::Shape => {
            if !matches!(c.schema.as_str(), SCHEMA | FULL_SCHEMA)
                || c.units.is_empty()
                || c.collection.initial_inventory.is_some()
            {
                return Err("unit workflows require explicit units and the scoped initial contract".into());
            }
            }
            UnitPolicyStep::FullInputs => {
            match (&c.full_contexts, c.schema.as_str()) {
                (None, SCHEMA) => {}
                (Some(contexts), FULL_SCHEMA)
                    if contexts.units.keys().collect::<Vec<_>>() == c.units.keys().collect::<Vec<_>>() =>
                {
                    if let Some(origin) = &contexts.worktree_origin {
                        artifact_path(&origin.retained_inputs)?;
                        for (unit, source) in &origin.baseline_unit_originals {
                            if let Some(registration) = &source.protected_registration {
                                crate::files::relative_path(&registration.path)?;
                                if !c.collection.push_branches.contains(&registration.branch)
                                    || !super::full_oid(&registration.commit)
                                    || registration.branch == source.branch
                                {
                                    return Err(format!(
                                        "invalid protected baseline registration for unit {unit}"
                                    ));
                                }
                            }
                            if let Some(detector) = &source.detector_artifact {
                                if detector.artifact_id == 0
                                    || detector.artifact_id == source.artifact_id
                                    || !crate::codec::is_digest(&detector.archive_sha256)
                                {
                                    return Err(format!(
                                        "invalid protected detector artifact for unit {unit}"
                                    ));
                                }
                            }
                            if !baseline_artifact(
                                c.units.contains_key(unit),
                                super::full_oid(&source.commit),
                                c.collection.push_branches.contains(&source.branch),
                                source.run,
                                source.attempt,
                                source.artifact_id,
                                crate::codec::is_digest(&source.archive_sha256),
                                source
                                    .download_action
                                    .strip_prefix("actions/download-artifact@")
                                    .is_some_and(super::branch_creation::github_oid),
                            ) {
                                return Err(format!(
                                    "invalid protected baseline artifact for unit {unit}"
                                ));
                            }
                        }
                        if let Some(policy) = &origin.initial_publication {
                            if let Some(path) = &policy.registration_path {
                                crate::files::relative_path(path)?;
                            }
                            if let Some(path) = &policy.correction_path {
                                crate::files::relative_path(path)?;
                                if policy.registration_path.as_ref() == Some(path) {
                                    return Err(
                                        "publication correction cannot edit the registration".into()
                                    );
                                }
                            }
                            let reference = &c.collection.branch_creation_base_ref;
                            if policy.actor_id == 0
                                || policy.owner_id == 0
                                || policy.template_id == 0
                                || c.standalone_profile.is_none()
                                || !reference.strip_prefix("refs/heads/").is_some_and(|branch| {
                                    c.collection
                                        .push_branches
                                        .iter()
                                        .any(|registered| registered == branch)
                                })
                                || c.collection
                                    .push_baselines
                                    .iter()
                                    .any(|rule| reference.starts_with(&rule.ref_prefix))
                            {
                                return Err("initial publication requires positive GitHub identities, a registered default branch push and a standalone profile".into());
                            }
                        }
                        for (target, source) in &origin.promotions {
                            let literal = |branch: &str| {
                                !branch.starts_with('-')
                                    && !branch.contains("..")
                                    && !branch.ends_with('.')
                                    && branch.split('/').all(|part| {
                                        !part.is_empty()
                                            && !part.starts_with('.')
                                            && !part.ends_with(".lock")
                                    })
                                    && branch.bytes().all(|b| {
                                        b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'/')
                                    })
                            };
                            if c.standalone_profile.is_none()
                                || target == source
                                || !literal(target)
                                || !literal(source)
                                || !c.collection.push_branches.contains(target)
                                || !c.collection.push_branches.contains(source)
                                || !c.collection.pull_request_branches.contains(target)
                                || c.collection.push_baselines.iter().any(|rule| {
                                    format!("refs/heads/{target}").starts_with(&rule.ref_prefix)
                                })
                            {
                                return Err("promotion requires separate registered development and target branches and a standalone profile".into());
                            }
                        }
                        if let Some(path) = &origin.integration_evidence {
                            artifact_path(path)?;
                        }
                        if c.job_gating.detector.evidence_directory.is_none()
                            || !c
                                .gather
                                .credential_environment
                                .iter()
                                .any(|name| name == "GH_TOKEN")
                            || !c
                                .gather
                                .inherit_environment
                                .iter()
                                .any(|name| name == "GH_TOKEN")
                        {
                            return Err("automatic worktree origin requires detector evidence and its registered GH_TOKEN transport".into());
                        }
                    }
                    let mut inputs = vec![(&contexts.collection, c.workflow(None)?)];
                    for (id, path) in &contexts.units {
                        inputs.push((path, c.workflow(Some(id))?));
                    }
                    for (path, workflow) in inputs {
                        crate::units::artifact_path(path)?;
                        separate_output(
                            Path::new(path).starts_with(&workflow.artifact_directory),
                            || path_overlap(path, &workflow.context_path),
                            "full context must be a separate declared upload input",
                        )?;
                    }
                }
                _ => {
                    return Err(
                        "v1 units are scoped; v2 requires exact full context mappings and short workflows"
                            .into(),
                    );
                }
            }
            }
            UnitPolicyStep::FullOutputs => {
            if let Some(contexts) = &c.full_contexts {
                let outputs: Vec<_> = std::iter::once(&c.collection.context_path)
                    .chain(c.units.values().map(|u| &u.context_path))
                    .chain([
                        &c.gather.manifest_path,
                        &c.gather.report_path,
                        &c.gather.download_directory,
                    ])
                    .collect();
                for input in std::iter::once(&contexts.collection).chain(contexts.units.values()) {
                    separate_output(true, || outputs.iter().any(|output| path_overlap(input, output)),
                        "full context overlaps provider publication")?;
                }
                if let Some(origin) = &contexts.worktree_origin {
                    separate_output(true, || outputs
                        .iter()
                        .copied()
                        .chain(std::iter::once(&contexts.collection))
                        .chain(contexts.units.values())
                        .chain(origin.integration_evidence.iter())
                        .any(|path| path_overlap(&origin.retained_inputs, path)),
                        "native retained input path overlaps provider input or publication")?;
                }
                let mut roots = vec![&c.collection.artifact_directory];
                for unit in c.units.values() {
                    separate_output(true, || roots.iter().any(|root| path_overlap(&unit.artifact_directory, root)),
                        "full units require separate upload ownership")?;
                    roots.push(&unit.artifact_directory);
                }
            }
            }
            UnitPolicyStep::Gate => {
            super::gating::validate(c, &c.job_gating)?;
            }
            UnitPolicyStep::Actions => {
            let policy = || super::validate_policy(&c.collection, c.schema == FULL_SCHEMA);
            if lock_selected(
                c.actions_lock.as_deref(),
                &c.collection.checkout_action,
                &c.collection.upload_artifact_action,
            )? {
                policy()?;
            } else {
                super::with_action_pins(&c.collection, policy)?;
            }
            }
            UnitPolicyStep::Jobs => {
            let mut names = BTreeSet::from([c.collection.name.clone()]);
                contexts.insert(c.collection.context_path.clone());
            for (id, unit) in &c.units {
                crate::units::id(id)?;
                if let Some(config) = &unit.judge_config {
                    if c.schema != FULL_SCHEMA {
                        return Err("unit judge_config requires full contexts".into());
                    }
                    relative_path(config)?;
                }
                super::validate_policy(&c.workflow(Some(id))?, c.schema == FULL_SCHEMA)?;
                let fresh_name = names.insert(unit.name.clone());
                unique_unit_context(fresh_name, || contexts.insert(unit.context_path.clone()))?;
            }
            }
            UnitPolicyStep::Transport => {
            crate::observed::CommandSpec {
                program: c.gather.program.clone(),
                args: vec![],
                env: BTreeMap::new(),
                timeout_seconds: c.gather.timeout_seconds,
                output_limit_bytes: c.gather.output_limit_bytes,
            }
            .validate()?;
            let inherited: BTreeSet<_> = c.gather.inherit_environment.iter().collect();
            let credentials: BTreeSet<_> = c.gather.credential_environment.iter().collect();
            if !transport_environment(
                c.gather.inherit_environment.len(),
                inherited.len(),
                c.gather.credential_environment.len(),
                credentials.len(),
                c.gather
                    .inherit_environment
                    .iter()
                    .chain(c.gather.environment.keys())
                    .any(|s| s.is_empty() || s.contains(['=', '\0'])),
                c.gather.environment.values().any(|s| s.contains('\0')),
                credentials.iter().any(|s| !inherited.contains(s)),
                c.gather.environment.keys().any(|s| credentials.contains(s)),
                ["GH_TOKEN", "GITHUB_TOKEN"].iter().any(|key| {
                    inherited.iter().any(|s| s.as_str() == *key)
                        && !credentials.iter().any(|s| s.as_str() == *key)
                }),
            ) {
                return Err("invalid transport environment or credential omission declaration".into());
            }
            }
            UnitPolicyStep::Retry => {
            if let Some(retry) = &c.gather.download_retry {
                let statuses: BTreeSet<_> = retry.http_statuses.iter().copied().collect();
                if !retry_policy(
                    retry.max_attempts,
                    retry.delay_seconds,
                    c.gather.timeout_seconds,
                    statuses.len(),
                    &retry.http_statuses,
                ) {
                    return Err("invalid bounded artifact download retry policy".into());
                }
            }
            }
            UnitPolicyStep::Collection => {
            for path in [&c.gather.manifest_path, &c.gather.report_path] {
                crate::units::artifact_path(path)?;
                collection_output_owner(path, &c.collection.artifact_directory, || contexts.insert(path.clone()))?;
            }
            if !c.gather.download_directory.ends_with('/') {
                return Err("download_directory must end /".into());
            }
            crate::units::artifact_path(c.gather.download_directory.trim_end_matches('/'))?;
            let inside = c.gather.download_directory.starts_with(&c.collection.artifact_directory);
            separate_output(inside, || contexts.iter().any(|p| p.starts_with(&c.gather.download_directory)),
                "download directory overlaps context/collection outputs")?;
            }
        }
        Ok(contexts)
    })
    .map(drop)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub(super) struct ScopedProfile {
    pub schema: String,
    pub judge: crate::observed::CommandSpec,
    pub units: Value,
    pub report_path: String,
    pub retained_reference: bool,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3ab1e2602b472a0d6006d784096e7aa4632af1e9bddecf5baecc678a33c5d34c Requests the scoped profile through the retained-artifacts-v1 capability.
pub(super) fn scoped_profile(root: &Path, c: &Config) -> Result<ScopedProfile, String> {
    read_scoped_profile(root, &c.collection.runner, &c.collection.check_config)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 478a2290f1bc64279c4a6ff3feb3f69e64380f0d4deb24c87a957e9048e7dca4 Requests only the selected scoped profile from the original runner.
fn read_scoped_profile(root: &Path, runner: &str, path: &str) -> Result<ScopedProfile, String> {
    crate::runtime_session::Session::query(
        root,
        runner,
        "retained-artifacts-v1",
        json!({"operation":"scoped-check-profile","path":path}),
    )
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Profile {
    pub units: BTreeMap<String, Unit>,
    pub report_path: String,
    pub judge: Option<crate::observed::CommandSpec>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 759cc6422aa005f910be6049734b6b949c9ca4b5488a576705a78340f3367a5e Decodes the installed check profile, comparing registered units and report paths with separate_upload.
pub(super) fn profile(root: &Path, c: &Config) -> Result<Profile, String> {
    let runner = &c.collection.runner;
    let profile = resolve_profile(
        c.standalone_profile.as_deref(),
        c.schema == FULL_SCHEMA,
        &c.collection.check_config,
        |path| {
            let scoped = read_scoped_profile(root, runner, path)?;
            standalone_report_admission(
                &scoped.schema,
                || {
                    scoped
                        .units
                        .as_object()
                        .is_some_and(|units| !units.is_empty())
                },
                || Path::new(&scoped.report_path).starts_with(&c.collection.artifact_directory),
                || path_overlap(&scoped.report_path, &c.collection.context_path),
            )?;
            Ok(())
        },
        |path| {
            let raw = crate::runtime_session::Session::selected_config(root, runner, path)?;
            let block: Option<Value> = crate::runtime_session::Session::query(
                root,
                runner,
                "judge-evidence-v1",
                json!({"operation":"full-execution-units","profile":raw}),
            )?;
            let block = block.ok_or("full provider requires registered full units")?;
            Ok(Profile {
                units: serde_json::from_value(block["units"].clone()).map_err(|e| e.to_string())?,
                report_path: block["report_path"]
                    .as_str()
                    .ok_or("full collection report path")?
                    .into(),
                judge: None,
            })
        },
        |path| {
            let profile = read_scoped_profile(root, runner, path)?;
            if profile.schema != "chrono-ci-check/v3" {
                return Err("v1 unit provider requires chrono-ci-check/v3".into());
            }
            Ok(Profile {
                units: serde_json::from_value(profile.units).map_err(|e| e.to_string())?,
                report_path: profile.report_path,
                judge: Some(profile.judge),
            })
        },
    )?;
    let units = &profile.units;
    profile_key_match(units.keys().eq(c.units.keys()))?;
    for (id, unit) in units {
        profile_report_owner(
            &unit.report_path,
            artifact_path,
            || Path::new(&unit.report_path).starts_with(&c.units[id].artifact_directory),
            || path_overlap(&unit.report_path, &c.units[id].context_path),
        )?;
    }
    separate_output(
        Path::new(&profile.report_path).starts_with(&c.collection.artifact_directory),
        || {
            [
                &c.collection.context_path,
                &c.gather.manifest_path,
                &c.gather.report_path,
                &c.gather.download_directory,
            ]
            .iter()
            .any(|path| path_overlap(path, &profile.report_path))
        },
        "collection report collides with provider outputs",
    )?;
    if let Some(contexts) = &c.full_contexts {
        for input in std::iter::once(&contexts.collection)
            .chain(contexts.units.values())
            .chain(
                contexts
                    .worktree_origin
                    .iter()
                    .map(|origin| &origin.retained_inputs),
            )
        {
            separate_output(
                true,
                || {
                    path_overlap(input, &profile.report_path)
                        || units.values().any(|u| path_overlap(input, &u.report_path))
                },
                "full context overlaps check report publication",
            )?;
        }
    }
    Ok(profile)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary acbe23acb466a2c797b6fee7476d246a95e85dcb78ca2031aa4dd87eebd08f3e Binds rendering without a lock reader to an explicit missing lock diagnostic.
pub fn render(c: &Config, config_path: &str) -> Result<BTreeMap<String, String>, String> {
    render_from(c, config_path, |_| {
        Err("unit rendering requires the registered actions_lock input".into())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 152c5e0d5b31c882eeb63eb5ce9387914ffdab08887f87dfbadf8c940747aa3a Supplies the registered reader and paths to load_render_inputs, then renders the resolved workflow.
pub fn render_from(
    c: &Config,
    config_path: &str,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<BTreeMap<String, String>, String> {
    validate(c)?;
    relative_path(config_path)?;
    render_source(config_path)?;
    let binding = c.template_branch_binding.as_ref();
    let (resolved, _) = load_render_inputs(
        (c.clone(), read),
        binding.map(|binding| binding.answers.as_str()),
        c.actions_lock
            .as_deref()
            .map(|path| (path, c.collection.workflow_path.as_str())),
        |(mut resolved, mut read), path| {
            let binding = binding.expect("registered template branch binding");
            relative_path(path)?;
            answers_repository(&binding.template_repository)?;
            binding.project(&mut resolved.collection, &read(path)?)?;
            Ok((resolved, read))
        },
        |(mut resolved, mut read), (path, workflow)| {
            let (checkout, upload) = super::actions_lock::resolve(&read(path)?, workflow)?;
            resolved.collection.checkout_action = checkout;
            resolved.collection.upload_artifact_action = upload;
            Ok((resolved, read))
        },
    )?;
    super::gating::render(&resolved, config_path)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c6abf2ead3e720b1dfea2af31e87bc9f433a897e88bb1b0284658dd86b8dfbae Reads the lock after native symlink checks.
pub(crate) fn read_lock(root: &Path, path: &str) -> Result<Vec<u8>, String> {
    fs::read(no_symlink_parents(root, path)?).map_err(|e| format!("{path}: {e}"))
}

#[cfg(verus_keep_ghost)]
use super::single_projection::{OutputChange, output_change};
use vstd::string::StringExecFns;

verus! {
pub(crate) type WorkflowOutput = (String,String);

/// Profile and cache policy must both succeed before consuming any lock input.
pub(crate) fn checked_render<P,T,C:FnOnce()->Result<(),String>,R:FnOnce()->Result<T,String>>(
    profile:Result<P,String>, cache:C, render:R,
) -> (out:Result<T,String>)
    requires profile is Ok ==> cache.requires(()),
        profile is Ok && cache.ensures((),Ok(())) ==> render.requires(()),
    ensures match profile {
        Err(e) => out == Err::<T,String>(e),
        Ok(_) => (out matches Err(e) && cache.ensures((),Err(e))) ||
            (cache.ensures((),Ok(())) && render.ensures((),out)),
    },
{
    profile?;
    cache()?;
    render()
}

/// The native iterator supplies the next owned path and contents, never a write decision.
pub(crate) fn queue_output<F:FnOnce(&WorkflowOutput)->Result<bool,String>>(
    mut writes:Vec<WorkflowOutput>, item:Option<WorkflowOutput>, verify:bool, inspect:F,
) -> (out:Result<Vec<WorkflowOutput>,String>)
    requires item is Some ==> inspect.requires((&item.unwrap(),)),
    ensures match item {
        None => out matches Err(e) && e@ == "projection output missing"@,
        Some(row) =>
            (out matches Err(e) && inspect.ensures((&row,),Err(e))) ||
            (inspect.ensures((&row,),Ok(true)) && out == Ok::<_,String>(writes)) ||
            (inspect.ensures((&row,),Ok(false)) && if verify {
                out matches Err(e) && e@ == "generated unit workflow drift: "@ + row.0@
            } else { out matches Ok(next) && next@ == writes@.push(row) }),
    },
{
    let Some(row) = item else { return Err("projection output missing".to_owned()); };
    let seen = inspect(&row);
    assert(inspect.ensures((&row,),seen));
    match output_change(seen?,verify) {
        OutputChange::Keep => {},
        OutputChange::Drift => return Err(String::from_str("generated unit workflow drift: ").concat(row.0.as_str())),
        OutputChange::Write => writes.push(row),
    }
    Ok(writes)
}

/// The detector has no publication step. Bind its fixed reader to verification.
pub(crate) fn fixed_projection<F:FnOnce(bool)->Result<Vec<WorkflowOutput>,String>>(
    plan:F,
) -> (out:Result<(),String>)
    requires plan.requires((true,)),
    ensures match out {
        Err(e) => plan.ensures((true,),Err(e)),
        Ok(()) => exists|rows:Vec<WorkflowOutput>| #[trigger] plan.ensures((true,),Ok(rows)),
    },
{
    let checked = plan(true);
    assert(plan.ensures((true,),checked));
    checked?;
    Ok(())
}

#[verifier::prophetic]
pub(crate) open spec fn wrote<F:Fn(&WorkflowOutput)->Result<(),String>>(
    row:WorkflowOutput, write:F,
) -> bool {
    exists|u:()| #[trigger] write.ensures((&row,),Ok(u))
}

#[verifier::prophetic]
pub(crate) open spec fn written<F:Fn(&WorkflowOutput)->Result<(),String>>(
    rows:Seq<WorkflowOutput>, write:F, n:int,
) -> bool {
    0 <= n <= rows.len() &&
        forall|j:int| 0 <= j < n ==> #[trigger] wrote(rows[j],write)
}

#[verifier::prophetic]
pub(crate) open spec fn failed_write<F:Fn(&WorkflowOutput)->Result<(),String>>(
    rows:Seq<WorkflowOutput>, write:F, error:String,
) -> bool {
    exists|i:int| 0 <= i < rows.len() && #[trigger] written(rows,write,i)
        && write.ensures((&rows[i],),Err(error))
}

/// A failed preflight has no writes. A failed write leaves the prior writes intact.
pub(crate) fn publish_outputs<F:Fn(&WorkflowOutput)->Result<(),String>>(
    plan:Result<Vec<WorkflowOutput>,String>, write:F,
) -> (out:Result<bool,String>)
    requires forall|i:int| plan is Ok && 0 <= i < plan.unwrap().len()
        ==> #[trigger] write.requires((&plan.unwrap()@[i],)),
    ensures match plan {
        Err(e) => out == Err::<bool,String>(e),
        Ok(rows) => match out {
            Ok(changed) => changed == (rows.len() != 0) && written(rows@,write,rows.len() as int),
            Err(e) => failed_write(rows@,write,e),
        },
    },
{
    let rows = plan?;
    let mut i = 0;
    while i < rows.len()
        invariant plan == Ok::<_,String>(rows), i <= rows.len(), written(rows@,write,i as int),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] write.requires((&rows@[j],)),
        decreases rows.len()-i,
    {
        let result = write(&rows[i]);
        assert(write.ensures((&rows@[i as int],),result));
        match result {
            Err(e) => {
                assert(write.ensures((&rows@[i as int],),Err(e)));
                assert(written(rows@,write,i as int));
                assert(failed_write(rows@,write,e));
                return Err(e);
            }
            Ok(_u) => {
                assert(write.ensures((&rows@[i as int],),Ok(_u)));
                assert(wrote(rows@[i as int],write));
            }
        }
        assert forall|j:int| 0 <= j < i+1 implies #[trigger] wrote(rows@[j],write) by {
            if j<i { assert(wrote(rows@[j],write)); }
        }
        assert(written(rows@,write,i+1));
        i += 1;
    }
    Ok(!rows.is_empty())
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3e72d89b0c1fda04b6fcbe17a4c7ad62649a0c1c55a90ed55ef5f8dd84113b69 Supplies profile/cache/render operations to checked_render and each owned map entry in visit order to queue_output with filesystem preflight.
fn projection_changes(
    root: &Path,
    path: &str,
    c: &Config,
    verify: bool,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Vec<(String, String)>, String> {
    let outputs = checked_render(
        profile(root, c),
        || super::cache::validate_registry(root, c.persistent_cache.as_ref(), false),
        || render_from(c, path, read),
    )?;
    let count = outputs.len();
    let (writes, _) = crate::verified_literals::visit(
        (Vec::new(), outputs.into_iter()),
        count,
        |(writes, mut outputs), _| {
            let writes = queue_output(writes, outputs.next(), verify, |(path, bytes)| {
                output_preflight(root, path, bytes, super::gating::MARKER)
            })?;
            Ok::<_, String>((writes, outputs))
        },
    )?;
    Ok(writes)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 898ee7c9242e241cfcbed9d4a45ac8b0482127a30f45f23677e86c760ad401b5 Passes fixed_projection's verification mode and the detector's fixed blob reader into projection_changes.
pub(crate) fn verify_fixed(
    root: &Path,
    path: &str,
    c: &Config,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    fixed_projection(|verify| projection_changes(root, path, c, verify, read))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2c7ac19f508c37ea180a4305d6c5b18b6bd6a6d8c2cd4160a058ed711e1eedae Supplies the local lock reader and passes each selected path and byte string to the filesystem writer in publish_outputs.
pub fn generate(root: &Path, path: &str, c: &Config, verify: bool) -> Result<bool, String> {
    let writes = projection_changes(root, path, c, verify, |input| read_lock(root, input));
    publish_outputs(writes, |(path, bytes)| {
        write_file(root, path, bytes.as_bytes())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ea36456b52ec49ba9acd7ea374f9976638c4eab8c2d0420c7577ac90efa5d718 Reads or creates the host configuration through branch and the same projection preflight.
pub fn init(root: &Path, incoming: Config) -> Result<bool, String> {
    let path = ".chrono-harness/ci/units.json";
    let existing = no_symlink_parents(root, path)?.exists();
    let c: Config = crate::verified_literals::branch(
        existing,
        || decode(&fs::read(root.join(path)).map_err(|e| e.to_string())?),
        || Ok(incoming),
    )?;
    if !existing {
        projection_changes(root, path, &c, false, |input| read_lock(root, input))?;
        write_file(
            root,
            path,
            &serde_json::to_vec_pretty(&c).map_err(|e| e.to_string())?,
        )?;
    }
    Ok(generate(root, path, &c, false)? || !existing)
}

verus! {
/// A detector checks its lock through the fixed renderer. Jobs must also
/// compare the optional lock in their own checkout, after the workflow.
pub(crate) enum CandidateInputs<'a> { Detector, Job(Option<&'a str>) }

#[derive(Clone, Copy)]
pub(crate) enum InputCheck { Detector, Provider, Revision }

#[verifier::prophetic]
pub(crate) open spec fn file_result<F:Fn(&str,&str)->Result<String,String>,R:Fn(&str)->Result<Vec<u8>,String>>(
    commit:&str, path:&str, check:InputCheck, show:F, read:R, out:Result<String,String>,
) -> bool {
    (out matches Err(e) && show.ensures((commit,path),Err(e))) ||
    (exists|text:String| #[trigger] show.ensures((commit,path),Ok(text)) && (
        (out matches Err(e) && read.ensures((path,),Err(e))) ||
        (exists|bytes:Vec<u8>| #[trigger] read.ensures((path,),Ok(bytes)) &&
            if vstd::utf8::encode_utf8(text@) == bytes@ { out == Ok::<String,String>(text) }
            else { out matches Err(e) && e@ == match check {
                InputCheck::Detector => "detector input differs from fixed candidate: "@ + path@,
                InputCheck::Provider => "unit provider input differs from fixed candidate: "@ + path@,
                InputCheck::Revision => "detector executed a different workflow source"@,
            } })
    ))
}

#[verifier::prophetic]
pub(crate) open spec fn same_file<F:Fn(&str,&str)->Result<String,String>,R:Fn(&str)->Result<Vec<u8>,String>>(
    commit:&str, path:&str, show:F, read:R,
) -> bool {
    exists|text:String| #[trigger] show.ensures((commit,path),Ok(text))
        && exists|bytes:Vec<u8>| #[trigger] read.ensures((path,),Ok(bytes))
            && vstd::utf8::encode_utf8(text@) == bytes@
}

pub(crate) fn fixed_file<F:Fn(&str,&str)->Result<String,String>,R:Fn(&str)->Result<Vec<u8>,String>>(
    commit:&str, path:&str, check:InputCheck, show:&F, read:&R,
) -> (out:Result<String,String>)
    requires (*show).requires((commit,path)),
        forall|t:String| #[trigger] (*show).ensures((commit,path),Ok(t)) ==> (*read).requires((path,)),
    ensures file_result(commit,path,check,*show,*read,out),
        out is Ok ==> same_file(commit,path,*show,*read),
{
    let fixed = (*show)(commit,path);
    assert((*show).ensures((commit,path),fixed));
    let text = fixed?;
    let local = (*read)(path);
    assert((*read).ensures((path,),local));
    let bytes = local?;
    if super::incremental_receipts::equal_bytes(text.as_str().as_bytes(),&bytes) {
        Ok(text)
    } else {
        let prefix = match check {
            InputCheck::Detector => "detector input differs from fixed candidate: ",
            InputCheck::Provider => "unit provider input differs from fixed candidate: ",
            InputCheck::Revision => return Err("detector executed a different workflow source".to_owned()),
        };
        Err(String::from_str(prefix).concat(path))
    }
}

/// Both routes stop at the first failed file. Never synthesize a lock
/// for an unlocked provider, or use the executed revision as the candidate.
pub(crate) fn candidate_inputs<F:Fn(&str,&str)->Result<String,String>,R:Fn(&str)->Result<Vec<u8>,String>>(
    candidate:&str, provider:&str, profile:&str, workflow:&str, job:CandidateInputs, show:F, read:R,
) -> (out:Result<(),String>)
    requires show.requires((candidate,provider)),
        same_file(candidate,provider,show,read)
            ==> show.requires((candidate,profile)),
        same_file(candidate,provider,show,read) && same_file(candidate,profile,show,read)
            ==> show.requires((candidate,workflow)),
        forall|lock:&str| job == CandidateInputs::Job(Some(lock))
            && same_file(candidate,provider,show,read) && same_file(candidate,profile,show,read) && same_file(candidate,workflow,show,read)
            ==> #[trigger] show.requires((candidate,lock)),
        forall|p:&str,t:String| (p == provider || p == profile || p == workflow ||
            (job matches CandidateInputs::Job(Some(lock)) && p == lock))
            && #[trigger] show.ensures((candidate,p),Ok(t)) ==> read.requires((p,)),
    ensures ({
        let d = if job is Detector { InputCheck::Detector } else { InputCheck::Provider };
        let a = same_file(candidate,provider,show,read);
        let b = same_file(candidate,profile,show,read);
        let c = same_file(candidate,workflow,show,read);
        match out {
            Ok(()) => a && b && c && match job {
                CandidateInputs::Job(Some(lock)) => same_file(candidate,lock,show,read),
                _ => true,
            },
            Err(e) => file_result(candidate,provider,d,show,read,Err(e))
                || (a && file_result(candidate,profile,d,show,read,Err(e)))
                || (a && b && file_result(candidate,workflow,d,show,read,Err(e)))
                || (a && b && c && match job {
                    CandidateInputs::Job(Some(lock)) => file_result(candidate,lock,d,show,read,Err(e)),
                    _ => false,
                }),
        }
    }),
{
    let check = if matches!(job,CandidateInputs::Detector) { InputCheck::Detector } else { InputCheck::Provider };
    fixed_file(candidate,provider,check,&show,&read)?;
    fixed_file(candidate,profile,check,&show,&read)?;
    fixed_file(candidate,workflow,check,&show,&read)?;
    if let CandidateInputs::Job(Some(lock)) = job {
        fixed_file(candidate,lock,check,&show,&read)?;
    }
    Ok(())
}

/// Only a fully matched job may resolve executables. The scoped profile
/// supplies one judge, while a full profile uses the registered schedule.
pub(crate) fn job_pins<J,T,S:FnOnce(J)->Result<T,String>,F:FnOnce()->Result<T,String>>(
    checked:Result<(),String>, judge:Option<J>, scoped:S, full:F,
) -> (out:Result<T,String>)
    requires checked is Ok && judge is Some ==> scoped.requires((judge.unwrap(),)),
        checked is Ok && judge is None ==> full.requires(()),
    ensures match checked {
        Err(e) => out == Err::<T,String>(e),
        Ok(()) => match judge {
            Some(j) => scoped.ensures((j,),out),
            None => full.ensures((),out),
        },
    },
{
    checked?;
    match judge { Some(j) => scoped(j), None => full() }
}

/// Preparation and retention must choose from the same scope. Validation
/// establishes that every registered unit has a path in the supplied map.
pub(crate) fn context_path<'a,'b,F:FnOnce(&'a str)->&'b String>(
    unit:Option<&'a str>, collection:&'b String, lookup:F,
) -> (path:&'b String)
    requires unit is Some ==> lookup.requires((unit.unwrap(),)),
    ensures match unit {
        None => path == collection,
        Some(id) => lookup.ensures((id,),path),
    },
{
    match unit { Some(id) => lookup(id), None => collection }
}

pub(crate) fn append_job_arguments<A, Append>(
    arguments: Option<A>, scope: &Option<Scope>, append: Append,
) -> (out: Result<(), String>)
    where Append: FnOnce(A, Vec<String>),
    requires forall|values: Vec<String>| arguments is Some
        && job_suffix(scope, values@) ==> #[trigger] append.requires((arguments.unwrap(), values)),
    ensures match arguments {
        None => out matches Err(e) && e@ == "missing canonical command"@,
        Some(args) => out.is_ok() && exists|values: Vec<String>|
            #[trigger] append.ensures((args, values), ()) && job_suffix(scope, values@),
    },
{
    let Some(args) = arguments else { return Err("missing canonical command".to_owned()); };
    let suffix = Scope::short_argv(scope);
    append(args, suffix);
    assert(append.ensures((args, suffix), ()));
    Ok(())
}

pub(crate) open spec fn job_suffix(scope: &Option<Scope>, argv: Seq<String>) -> bool {
    match scope {
        None => argv.len() == 0,
        Some(Scope::Unit { unit }) => argv.len() == 2 && argv[0]@ == "--unit"@ && argv[1]@ == unit@,
        Some(Scope::Collect { .. }) => argv.len() == 1 && argv[0]@ == "--collect"@,
    }
}

/// A push projects its native endpoints. Only a pull consumes the
/// publication observation, and neither route can run without a base.
pub(crate) fn automatic_round<'a,T,P:FnOnce(&'a str,&'a str)->T,R:FnOnce(&'a str,&'a str)->Result<T,String>>(
    event:&str, base:Option<&'a str>, candidate:&'a str, push:P, pull:R,
) -> (out:Result<T,String>)
    requires base is Some && event@ == "push"@ ==> push.requires((base.unwrap(),candidate)),
        base is Some && event@ == "pull_request"@ ==> pull.requires((base.unwrap(),candidate)),
    ensures match base {
        None => out matches Err(e) && e@ == "full automatic round requires a base"@,
        Some(b) => if event@ == "push"@ {
            out is Ok && push.ensures((b,candidate),out.unwrap())
        } else if event@ == "pull_request"@ { pull.ensures((b,candidate),out) }
        else { out matches Err(e) && e@ == "unsupported automatic context event"@ },
    },
{
    let Some(b) = base else { return Err("full automatic round requires a base".to_owned()); };
    if event == "push" { Ok(push(b,candidate)) }
    else if event == "pull_request" { pull(b,candidate) }
    else { Err("unsupported automatic context event".to_owned()) }
}

/// A supplied exact context is read directly. An automatic context must
/// first be published, then read back from the same registered path.
pub(crate) fn context_bytes<'a,W:FnOnce(&'a str,Vec<u8>)->Result<(),String>,R:FnOnce(&'a str)->Result<Vec<u8>,String>>(
    path:&'a str, generated:Result<Option<Vec<u8>>,String>, write:W, read:R,
) -> (out:Result<Vec<u8>,String>)
    requires forall|raw:Vec<u8>| generated == Ok::<_,String>(Some(raw))
            ==> #[trigger] write.requires((path,raw)),
        generated == Ok::<_,String>(None) ==> read.requires((path,)),
        forall|raw:Vec<u8>| generated == Ok::<_,String>(Some(raw))
            && #[trigger] write.ensures((path,raw),Ok(())) ==> read.requires((path,)),
    ensures match generated {
        Err(e) => out == Err::<Vec<u8>,String>(e),
        Ok(None) => read.ensures((path,),out),
        Ok(Some(raw)) => (out matches Err(e) && write.ensures((path,raw),Err(e))) ||
            (write.ensures((path,raw),Ok(())) && read.ensures((path,),out)),
    },
{
    if let Some(raw) = generated? {
        let saved = write(path,raw);
        assert(write.ensures((path,raw),saved));
        saved?;
    }
    read(path)
}

/// A missing job ID here means collection. A bare check has no scope at all.
pub(crate) fn job_event<'a,T,F>(unit:Option<&'a str>, gather:&Gather, produce:F)
    -> (out:Result<T,String>)
    where F:FnOnce(Option<&'a str>,Option<Scope>)->Result<T,String>,
    requires forall|scope:Scope| (match unit {
            Some(id) => scope matches Scope::Unit{unit:name} && name@ == id@,
            None => scope matches Scope::Collect{manifest:path} && path@ == gather.manifest_path@,
        }) ==> #[trigger] produce.requires((unit,Some(scope))),
    ensures exists|scope:Scope| #[trigger] produce.ensures((unit,Some(scope)),out)
        && match unit {
            Some(id) => scope matches Scope::Unit{unit:name} && name@ == id@,
            None => scope matches Scope::Collect{manifest:path} && path@ == gather.manifest_path@,
        },
{
    let scope = Scope::for_job(unit,gather);
    let out = produce(unit,Some(scope));
    assert(produce.ensures((unit,Some(scope)),out));
    out
}

pub(crate) fn bare_event<T,F:FnOnce(Option<&str>,Option<Scope>)->Result<T,String>>(produce:F)
    -> (out:Result<T,String>)
    requires produce.requires((None,None)),
    ensures produce.ensures((None,None),out),
{
    produce(None,None)
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0bb85fb40d1cccc884c3ee980fd7bcaa45704ed17aa6dee900bf0d2e39077ac7 Supplies native event inputs and forwards the job_event pair unchanged to prepare_scope.
pub fn prepare(
    root: &Path,
    path: &str,
    c: &Config,
    unit: Option<&str>,
    event: &str,
    payload: &Value,
    revision: &str,
) -> Result<Value, String> {
    job_event(unit, &c.gather, |id, scope| {
        prepare_scope(root, path, c, id, scope, event, payload, revision)
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1858aa11923668423809efaf5fb98dd980804f164a9fe397c92f4f6496cb7d61 Supplies native event inputs and forwards the bare_event pair unchanged to prepare_scope.
pub(crate) fn prepare_all(
    root: &Path,
    path: &str,
    c: &Config,
    event: &str,
    payload: &Value,
    revision: &str,
) -> Result<Value, String> {
    bare_event(|id, scope| prepare_scope(root, path, c, id, scope, event, payload, revision))
}
#[cfg(not(verus_keep_ghost))]
#[allow(clippy::too_many_arguments)]
// verus-boundary b0a5b13dbf145b44f280b81b8b6e116380d251eeccf0cb5005360b5874bebab0 Supplies Git and checkout observations to candidate_inputs, binds the scoped program and its configured PATH after job_pins selection and serializes scope and full context.
fn prepare_scope(
    root: &Path,
    path: &str,
    c: &Config,
    unit: Option<&str>,
    scope: Option<Scope>,
    event: &str,
    payload: &Value,
    revision: &str,
) -> Result<Value, String> {
    generate(root, path, c, true)?;
    let profile = profile(root, c)?;
    let w = c.workflow(unit)?;
    let detection = super::gating::native_detection(root, path, c, event, payload, revision)?;
    let mut context = super::prepare_policy_fixed(
        root,
        &w,
        event,
        payload,
        revision,
        c.schema == FULL_SCHEMA,
        Some(&detection),
        false,
    )?;
    context["detection"] = detection;
    context["native_run"] =
        serde_json::to_value(super::gating::native_run(unit)?).map_err(|e| e.to_string())?;
    append_job_arguments(
        context["canonical_argv"].as_array_mut(),
        &scope,
        |argv, suffix| {
            argv.extend(suffix.into_iter().map(Value::String));
        },
    )?;
    context["scope"] = serde_json::to_value(scope).map_err(|e| e.to_string())?;
    context["provider_sha256"] = json!(file_identity(&root.join(path))?.0);
    context["check_config_sha256"] = json!(file_identity(&root.join(&w.check_config))?.0);
    let candidate_owned = context["candidate"]
        .as_str()
        .ok_or("candidate missing")?
        .to_string();
    let candidate = candidate_owned.as_str();
    let facts = event_git::EventGit::new(root, &w, candidate)?;
    let checked = candidate_inputs(
        candidate,
        path,
        &w.check_config,
        &w.workflow_path,
        CandidateInputs::Job(c.actions_lock.as_deref()),
        |commit, input| facts.show(commit, input),
        |input| fs::read(root.join(input)).map_err(|e| e.to_string()),
    );
    let pins = job_pins(
        checked,
        profile.judge.as_ref(),
        |judge| {
            let judge = crate::files::resolve_program(
                root,
                &judge.program,
                judge.env.get("PATH").map(String::as_str),
            )?;
            Ok(
                json!({"runner_sha256":installed_runner_sha256(root, &w.runner)?,"judge_sha256":file_identity(&judge)?.0}),
            )
        },
        || super::full::executable_pins(root, &w.check_config, &w.runner),
    )?;
    context["executables"] = pins;
    if let Some(contexts) = &c.full_contexts {
        let path = context_path(unit, &contexts.collection, |id| &contexts.units[id]);
        let generated =
            crate::verified_literals::optional(contexts.worktree_origin.as_ref(), |inputs| {
                let round = automatic_round(
                    event,
                    context["base"].as_str(),
                    candidate,
                    |base, candidate| {
                        json!({
                            "schema_version":2, "run_kind":"push", "operation":"validate.delta",
                            "base":base, "dev_tip":base, "candidate":candidate,
                            "retained_inputs":inputs.retained_inputs
                        })
                    },
                    |base, candidate| {
                        let observation: super::full::OriginObservation = serde_json::from_value(
                            context["detection"]["worktree_observation"].clone(),
                        )
                        .map_err(|error| format!("missing GitHub publication: {error}"))?;
                        observation.context(base, candidate, inputs)
                    },
                )?;
                serde_json::to_vec(&round).map_err(|error| error.to_string())
            });
        let raw = context_bytes(
            path,
            generated,
            |path, raw| write_file(root, path, &raw),
            |path| {
                fs::read(no_symlink_parents(root, path)?)
                    .map_err(|e| format!("missing registered exact full context {path}: {e}"))
            },
        )?;
        let ctx = super::full::automatic_context(&raw, event, payload, &context)?;
        context["full_context"] = json!({"path":path,"sha256":crate::files::sha256(&raw),"semantic_digest":crate::value_digest(&ctx)?});
    }
    Ok(context)
}
