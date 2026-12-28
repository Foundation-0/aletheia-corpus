import Init

namespace Symmetric

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Stage where
  gates : List (Int × Int)
  outputs : List Int

-- BEGIN CIRCUIT
