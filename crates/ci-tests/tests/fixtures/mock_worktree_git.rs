#![allow(unexpected_cfgs)]
#![cfg(not(verus_keep_ghost))]

use std::{
    env, fs,
    io::{self, Write},
    path::PathBuf,
    process::ExitCode,
};

fn main() -> ExitCode {
    assert_eq!(env::var("GIT_OPTIONAL_LOCKS").as_deref(), Ok("0"));
    let args: Vec<_> = env::args().skip(1).collect();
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
