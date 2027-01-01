import tempfile, subprocess, shutil
from pathlib import Path
up = Path.home() / 'Projects/grok-swarm'
out = Path('upstream_patch').resolve()
shutil.copyfile(up/'SOURCE_REV', out/'SOURCE_REV')
with tempfile.TemporaryDirectory() as d:
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=d)
    git('init','-q')
    base = Path(d)/'crates/codegen'
    pager = base/'xai-grok-pager/src'
    main = base/'xai-grok-pager-bin/src/main.rs'
    lib = pager/'lib.rs'
    cli = pager/'app/cli.rs'
    for f in (main, lib, cli):
        f.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(up/f.relative_to(d), f)
    git('add','.')
    lib.write_text(lib.read_text().replace('pub mod startup;', 'pub mod startup;\npub mod swarm;'))
    cli.write_text(cli.read_text().replace('    /// Manage running leader processes', '''    /// Coordinate local multi-agent workers on a shared board
    Swarm(crate::swarm::SwarmArgs),
    /// Manage running leader processes''',1))
    main.write_text(main.read_text().replace('            | Command::Mcp(_)', '            | Command::Swarm(_)\n            | Command::Mcp(_)').replace('            Command::Mcp(mcp_args) => {','''            Command::Swarm(args) => return xai_grok_pager::swarm::run(args),
            Command::Mcp(mcp_args) => {'''))
    shutil.copyfile(out/'swarm.rs', pager/'swarm.rs')
    git('add','-N','.')
    (out/'grok-swarm.patch').write_bytes(git('diff','--src-prefix=a/','--dst-prefix=b/'))
    git('apply','--check','--reverse',str(out/'grok-swarm.patch'))
subprocess.run(['git','apply','--check',str(out/'grok-swarm.patch')],cwd=up, check=True)
