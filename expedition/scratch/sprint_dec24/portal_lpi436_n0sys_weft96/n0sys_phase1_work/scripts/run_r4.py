"""Script entry point for the bundle verification and sealing command."""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from n0sys.run_r4 import main


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
