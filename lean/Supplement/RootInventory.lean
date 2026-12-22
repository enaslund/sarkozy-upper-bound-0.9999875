module

public import Supplement.HistoricalRootIds
public import Supplement.RootCount20
public import Supplement.RootCount22
public import Supplement.PartitionData20
public import Supplement.PartitionData22

@[expose] public section

/-! # Exact size of the physical compressed partitions and replayed root IDs -/

namespace Sarkozy.HistoricalRoots

open Sarkozy.Extraction Sarkozy.F3Kernel Sarkozy.Supplement.PartitionData

theorem LL20_root_card :
    (compressedPartition edgeRank (decT LL20.ET)).card = 109200 := by
  rw [← keyData_eq_compressed LL20_wellFormedT LL20_roots_eq_compressed,
    keyData_card_eq_length LL20_wellFormedT, LL20_key_count]

theorem LL22_root_card :
    (compressedPartition edgeRank (decT LL22.ET)).card = 92484 := by
  rw [← keyData_eq_compressed LL22_wellFormedT LL22_roots_eq_compressed,
    keyData_card_eq_length LL22_wellFormedT, LL22_key_count]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The actual LL20 token headers are the original producer's classes 0 and 384. -/
theorem LL20_replayed_ids :
    ([0,384].filterMap fun i => (producerKeys LL20)[i]?) = rootKeys LL20Replay.tokens := by
  rw [LL20Replay.root_keys]
  decide +kernel

/-- The actual LL22 token headers are the original producer's classes 0 and 165. -/
theorem LL22_replayed_ids :
    ([0,165].filterMap fun i => (producerKeys LL22)[i]?) = rootKeys LL22Replay.tokens := by
  rw [LL22Replay.root_keys]
  decide +kernel

end Sarkozy.HistoricalRoots
