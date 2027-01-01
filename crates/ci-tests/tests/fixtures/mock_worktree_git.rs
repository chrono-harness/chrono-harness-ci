#![allow(unexpected_cfgs)]
#![cfg(not(verus_keep_ghost))]

use std::{
    env, fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

fn record_comparison_request(number: &str) {
    let mut log = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(".git/comparison-order")
        .unwrap();
    writeln!(log, "{number}").unwrap();
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().skip(1).collect();
    let argv: Vec<_> = args.iter().map(String::as_str).collect();
    if Path::new(&env::args_os().next().unwrap()).ends_with("bash") {
        return patterns(&argv);
    }
    if Path::new(&env::args_os().next().unwrap()).ends_with("gh") {
        let base = "a".repeat(40);
        let first = "b".repeat(40);
        let head = "c".repeat(40);
        let endpoint = format!("repos/example/test/compare/{base}...{head}");
        let schedule = Path::new(".git/comparison-pages");
        let scheduled = schedule.is_dir();
        let paged = Path::new(".git/comparison-page-1").exists();
        let page = if scheduled {
            assert!(!paged);
            let order = fs::read_to_string(schedule.join("requests")).unwrap();
            let received = fs::read_to_string(".git/comparison-order").unwrap_or_default();
            let page = argv.get(7).copied().unwrap_or_default();
            let number = page.strip_prefix("page=");
            record_comparison_request(number.unwrap_or("missing page"));
            assert!(order.starts_with(&received));
            let next = order[received.len()..]
                .lines()
                .next()
                .expect("unexpected page request");
            assert_eq!(number, Some(next));
            page
        } else if paged {
            let page = argv[7];
            assert!(matches!(page, "page=1" | "page=2"));
            page
        } else {
            "page=1"
        };
        assert_eq!(
            argv,
            [
                "api",
                "--method",
                "GET",
                &endpoint,
                "-F",
                "per_page=100",
                "-F",
                page,
                "--jq",
                "{base: .merge_base_commit.sha, total: .total_commits, commits: [.commits[].sha]}"
            ]
        );
        fs::write(".git/compared", endpoint).unwrap();
        let response = if scheduled || paged {
            let number = page.strip_prefix("page=").unwrap();
            let path = if scheduled {
                schedule.join(number)
            } else {
                record_comparison_request(number);
                format!(".git/comparison-page-{number}").into()
            };
            fs::read_to_string(path).unwrap()
        } else {
            fs::read_to_string(".git/comparison").unwrap_or_else(|_| {
                serde_json::json!({"base":base,"total":2,"commits":[first,head]}).to_string()
            })
        };
        println!("{response}");
        return ExitCode::SUCCESS;
    }
    assert_eq!(io::stdin().read(&mut [0]).unwrap(), 0);
    if !matches!(argv.as_slice(), ["cat-file", "commit", _]) {
        assert_eq!(env::var("GIT_OPTIONAL_LOCKS").as_deref(), Ok("0"));
    }
    if let Ok(case) = env::var("CI_GIT_CASE") {
        return match case.as_str() {
            "route" => route(&argv),
            "checkout" => checkout(&argv),
            "manifest" => manifest(&argv),
            "tree" => {
                assert_eq!(
                    argv,
                    [
                        "ls-files",
                        "-z",
                        "--cached",
                        "--others",
                        "--exclude-standard"
                    ]
                );
                io::stdout()
                    .write_all(&fs::read(".git/listing").unwrap())
                    .unwrap();
                ExitCode::SUCCESS
            }
            _ => panic!("unexpected case {case}"),
        };
    }
    let root = PathBuf::from(env::var_os("MOCK_WORKTREE_ROOT").unwrap());
    if args == ["rev-parse", "--show-toplevel"] {
        println!("{}", root.display());
        return ExitCode::SUCCESS;
    }
    assert_eq!(
        args,
        [
            "ls-files",
            "-t",
            "--stage",
            "--cached",
            "--others",
            "--exclude-standard",
            "-z"
        ]
    );
    assert_eq!(env::current_dir().unwrap(), root);
    match fs::read(root.join(".git/observation")) {
        Ok(bytes) => {
            io::stdout().write_all(&bytes).unwrap();
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("cannot read fixture index: {error}");
            ExitCode::from(128)
        }
    }
}

fn route(args: &[&str]) -> ExitCode {
    let head = env::var("OBSERVED_HEAD").unwrap();
    if args == ["rev-parse", "--verify", "HEAD^{commit}"] {
        println!("{head}");
    } else {
        assert_eq!(
            args,
            [
                "--literal-pathspecs",
                "ls-tree",
                "-z",
                "--full-tree",
                "--format=%(objectmode)",
                &head,
                "--",
                "pin.toml"
            ]
        );
        match env::var("ENTRY").unwrap().as_str() {
            "error" => {
                eprintln!("cannot read fixture mode");
                return ExitCode::FAILURE;
            }
            "absent" => (),
            "no-terminator" => print!("100644"),
            "two-records" => print!("100644\x00100755\x00"),
            mode => print!("{mode}\0"),
        }
    }
    ExitCode::SUCCESS
}

fn patterns(args: &[&str]) -> ExitCode {
    use sha2::{Digest, Sha256};
    assert_eq!(&args[..3], ["--noprofile", "--norc", "-c"]);
    // Pin the scope script sent as one argument. Never evaluate it.
    assert_eq!(
        Sha256::digest(args[3].as_bytes())
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>(),
        "6fc68316af5776de60a193919628369e4fe4aa99c27dfba4ab2674add90aaded"
    );
    assert_eq!(args[4], "scope");
    assert!(env::var_os("BASH_ENV").is_none());
    if Path::new(".git/record-optional-checkout").exists() {
        fs::write(".git/optional-bash-called", "").unwrap();
        assert_eq!(&args[5..], ["[ab]*", "!*skip"]);
        let input = io::read_to_string(io::stdin()).unwrap();
        if let Ok(frame) = fs::read_to_string(".git/bash-frame") {
            assert_eq!(input, "a\nb\0b file\0");
            print!("{frame}");
            if Path::new(".git/bash-failed").exists() {
                eprintln!("fixture Bash failure");
                return ExitCode::from(3);
            }
            return ExitCode::SUCCESS;
        }
        assert_eq!(input, "a\nb\0");
        print!("10");
        return ExitCode::SUCCESS;
    }
    assert_eq!(io::read_to_string(io::stdin()).unwrap(), "a\nb\0");
    match &args[5..] {
        ["[ab]*"] => print!("10"),
        ["*", "![ab]*"] => print!("11"),
        other => panic!("unexpected patterns {other:?}"),
    }
    ExitCode::SUCCESS
}

fn checkout(args: &[&str]) -> ExitCode {
    let record_checkout = Path::new(".git/record-checkout").exists();
    if record_checkout || Path::new(".git/record-optional-checkout").exists() {
        let mut calls = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(".git/checkout-calls")
            .unwrap();
        writeln!(calls, "{}", args.join(" ")).unwrap();
    }
    let base = "a".repeat(40);
    let tip = "b".repeat(40);
    let head = fs::read_to_string(".git/HEAD").unwrap();
    let missing = "1".repeat(40);
    let remote = Path::new(".git/remote");
    let orphan = Path::new(".git/orphan");
    let release = Path::new(".git/release-fixture");
    match args {
        ["rev-parse", "--verify", "HEAD"] => {
            if record_checkout {
                assert!(!Path::new("changed").exists());
            }
            if Path::new(".git/checkout-head-fault").exists() {
                eprintln!("fixture HEAD refused");
                return ExitCode::from(31);
            }
            if Path::new(".git/checkout-head-trailing").exists() {
                print!("{head} \t\r\n");
            } else {
                println!("{head}");
            }
        }
        ["show", "-s", "--format=%P", _] if Path::new(".git/checkout-parents-fault").exists() => {
            eprintln!("fixture parents refused");
            return ExitCode::from(32);
        }
        ["show", "-s", "--format=%P", oid] if *oid == head => {
            if Path::new(".git/checkout-parents-reversed").exists() {
                println!("{tip} {base}");
            } else if Path::new(".git/checkout-parents-whitespace").exists() {
                print!(" \t{base}\t  {tip}\r\n");
            } else {
                println!("{base} {tip}");
            }
        }
        ["cat-file", "commit", oid] if *oid == head => {
            fs::write(".git/read-commit", oid).unwrap();
            if Path::new(".git/head-object").exists() {
                io::stdout()
                    .write_all(&fs::read(".git/head-object").unwrap())
                    .unwrap();
            } else {
                println!("tree {head}\nparent {base}\nparent {tip}\n\nsubject");
            }
        }
        ["cat-file", "commit", oid] if *oid == tip => {
            fs::write(".git/read-commit", oid).unwrap();
            assert_eq!(fs::read_to_string(".git/fetched").unwrap(), tip);
            println!("tree {head}\nparent {base}\n\nfirst");
        }
        ["cat-file", "-e", commit] if *commit == format!("{tip}^{{commit}}") => {
            return ExitCode::from(128);
        }
        ["fetch", "--quiet", "--no-tags", "--depth=1", "origin", oid] if *oid == tip => {
            fs::write(".git/fetched", oid).unwrap();
        }
        ["cat-file", "-e", commit] if *commit == format!("{missing}^{{commit}}") => {
            return ExitCode::from(128);
        }
        ["cat-file", "-e", commit]
            if *commit == format!("{base}^{{commit}}")
                && Path::new(".git/base-probe-fault").exists() =>
        {
            eprintln!("fixture probe unavailable");
            return ExitCode::from(17);
        }
        ["fetch", "--quiet", "--no-tags", "--depth=1", "origin", oid]
            if *oid == base && Path::new(".git/base-probe-fault").exists() =>
        {
            if Path::new(".git/base-fetch-fault").exists() {
                eprintln!("fixture fetch refused");
                return ExitCode::from(23);
            }
        }
        ["cat-file", "-e", commit] => assert!(
            [&base, &head]
                .iter()
                .any(|oid| *commit == format!("{oid}^{{commit}}"))
        ),
        ["fetch", "--quiet", "--no-tags", "--depth=1", "origin", oid] if *oid == missing => {
            fs::write(".git/fetched", oid).unwrap();
            return ExitCode::from(128);
        }
        [
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-renames",
            "--name-only",
            "-z",
            old,
            new,
            "--",
        ] if *new == head => {
            if *old == base {
                if Path::new(".git/name-only-diff-fault").exists() {
                    print!("a\nb\0");
                    eprintln!("fixture name-only diff refused");
                    return ExitCode::from(33);
                }
                if !Path::new(".git/name-only-diff-empty").exists() {
                    if Path::new(".git/name-only-diff-unterminated").exists() {
                        print!("a\nb");
                    } else {
                        print!("a\nb\0");
                        if Path::new(".git/bash-frame").exists() {
                            print!("b file\0");
                        }
                    }
                }
            } else {
                assert_eq!(*old, head);
            }
        }
        [
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--name-status",
            "-z",
            "--find-renames",
            old,
            new,
            "--",
        ] if *new == head => {
            if *old == base && Path::new(".git/diff-fault").exists() {
                print!("A\0a\nb\0");
                eprintln!("fixture diff refused");
                return ExitCode::from(27);
            }
            if *old == base && Path::new(".git/manifest-write-blocked").exists() {
                fs::create_dir("changed").unwrap();
            }
            if *old == base && Path::new(".git/rename-then-add").exists() {
                print!("R100\0renamed\0a\0A\0b\0");
            } else if *old == base {
                print!("A\0a\nb\0");
            } else {
                assert_eq!(*old, head);
            }
        }
        ["worktree", "list", "--porcelain", "-z"] => {
            if record_checkout {
                assert_eq!(fs::read("changed").unwrap(), b"a\nb\0");
            }
            let frame = Path::new(".git/worktree-list-frame");
            if frame.exists() {
                io::stdout().write_all(&fs::read(frame).unwrap()).unwrap();
            } else {
                print!("worktree /checkout\0HEAD {head}\0detached\0\0");
                if Path::new(".git/linked").exists() {
                    print!("worktree /other\0HEAD {base}\0detached\0\0");
                }
            }
            if Path::new(".git/worktree-list-fault").exists() {
                eprintln!("fixture worktree list refused");
                return ExitCode::from(34);
            }
        }
        ["remote"] | ["for-each-ref", "--format=%(refname)", "refs/remotes"]
            if release.is_dir() =>
        {
            let command = args[0];
            let listing = fs::read(release.join(format!("{command}-listing"))).unwrap();
            io::stdout().write_all(&listing).unwrap();
            if fs::read_to_string(release.join("list-error"))
                .ok()
                .as_deref()
                == Some(command)
            {
                eprintln!("fixture {command} listing refused");
                return ExitCode::from(36);
            }
        }
        ["remote", "remove", "--", name] if release.is_dir() => {
            if fs::read_to_string(release.join("remote-error"))
                .ok()
                .as_deref()
                == Some(*name)
            {
                eprintln!("fixture remote {name:?} refused");
                return ExitCode::from(37);
            }
            fs::remove_file(release.join(format!("remote-{name}"))).unwrap();
        }
        ["remote"] => {
            if remote.exists() {
                println!("origin");
            }
        }
        ["remote", "remove", "--", "origin"] => fs::remove_file(remote).unwrap(),
        ["for-each-ref", "--format=%(refname)", "refs/remotes"] => {
            for (file, reference) in [
                ("orphan", "refs/remotes/orphan/old"),
                ("refused", "refs/remotes/orphan/refused"),
                ("remaining", "refs/remotes/orphan/remaining"),
            ] {
                if Path::new(".git").join(file).exists() {
                    println!("{reference}");
                }
            }
        }
        ["update-ref", "--no-deref", "-d", "refs/remotes/orphan/old"] => {
            fs::remove_file(orphan).unwrap()
        }
        [
            "update-ref",
            "--no-deref",
            "-d",
            "refs/remotes/orphan/refused",
        ] => {
            if Path::new(".git/ref-removal-fault").exists() {
                eprintln!("fixture refused remote-tracking ref deletion");
                return ExitCode::from(128);
            }
            fs::remove_file(".git/refused").unwrap();
        }
        [
            "update-ref",
            "--no-deref",
            "-d",
            "refs/remotes/orphan/remaining",
        ] => {
            fs::remove_file(".git/remaining").unwrap();
        }
        _ => panic!("unexpected checkout command {args:?}"),
    }
    ExitCode::SUCCESS
}

fn manifest(args: &[&str]) -> ExitCode {
    let base = "a".repeat(40);
    match args {
        [
            "rev-parse",
            "--verify",
            "--end-of-options",
            "missing-revision^{commit}",
        ] => {
            eprintln!("unknown fixture revision");
            return ExitCode::from(128);
        }
        ["rev-parse", "--verify", "--end-of-options", oid]
            if *oid == format!("{base}^{{commit}}") =>
        {
            println!("{base}")
        }
        [
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--name-status",
            "-z",
            "--find-renames",
            oid,
            "--",
        ] if *oid == base => {
            print!("D\0gone\0D\0ignored\0D\0kept\0D\0link\0D\0mode\0R100\0renamed\0");
            if !Path::new(".git/incomplete").exists() {
                print!("name\nnew\0");
            }
        }
        ["ls-files", "--cached", "-z"] => print!("gone\0name\nnew\0"),
        ["ls-files", "--others", "--exclude-standard", "-z"] => {
            print!("fresh\tentry\0kept\0link\0mode\0");
            if Path::new("renamed").exists() {
                print!("renamed\0");
            }
        }
        ["ls-tree", "-r", "-z", oid] if *oid == base => {
            // Each original blob held its own filename, except the link to kept.
            for (file, oid) in [
                ("gone", "bc99ab0395bd95dcc9bd3ba97c0342049586208d"),
                ("ignored", "5537770d04ec8aaf7bae2d9ff78866de86df415c"),
                ("kept", "1cff52e8f9895f9fc09c3ba990196819913e9c83"),
                ("link", "1cff52e8f9895f9fc09c3ba990196819913e9c83"),
                ("mode", "95338077e6a8e654a5c8e11a38047998d09a95d9"),
                ("renamed", "c00c7d37a1de022895b270e6fc3d9f10623a23ce"),
            ] {
                let mode = if file == "link" { "120000" } else { "100644" };
                print!("{mode} blob {oid}\t{file}\0");
            }
        }
        _ => panic!("unexpected manifest command {args:?}"),
    }
    ExitCode::SUCCESS
}
