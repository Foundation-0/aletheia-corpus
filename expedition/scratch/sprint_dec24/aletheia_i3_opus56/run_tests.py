import sys
import unittest

root = sys.argv[1]
sys.path.insert(0, root + "/tests")
sys.path.insert(0, root)
names = sys.argv[2:]
loader = unittest.TestLoader()
if names:
    suite = loader.loadTestsFromNames(names)
else:
    suite = loader.discover(root + "/tests", pattern="test_*.py")
runner = unittest.TextTestRunner(verbosity=1)
result = runner.run(suite)
sys.exit(0 if result.wasSuccessful() else 1)
