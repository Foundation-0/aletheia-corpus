import sys; sys.path.insert(0, sys.argv.pop(1)); from aletheia.cli import main; sys.exit(main(sys.argv[1:]))
