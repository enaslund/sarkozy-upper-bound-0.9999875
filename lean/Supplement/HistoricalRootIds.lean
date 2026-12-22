module

public import Supplement.RootDistinct

/-! # Root numbers in the historical tree files

For each first edge, the producer numbers the row/column arm roots first and
the disjoint-pair roots second. Within each part it visits the physical edges
in column-major order. The corner bits count upwards, skipping impossible
assignments. Packed headers are sparse integers. The raw traversal in `keys`
interleaves the two kinds for each second edge.
-/

@[expose] public section

namespace Sarkozy.HistoricalRoots

open Sarkozy.F3Kernel

def isArmKey (k : ℕ) : Bool := Nat.land (Nat.shiftRight k 24) 1 == 0

def producerKeysAt (G : Consts) (es : List Edge) (e : Edge) : List ℕ :=
  let ks := keysAt G es e
  ks.filter isArmKey ++ ks.filter (fun k => !isArmKey k)

def producerKeys (G : Consts) : List ℕ :=
  let es := edges G
  es.flatMap (producerKeysAt G es)

theorem producerKeys_perm (G : Consts) : (producerKeys G).Perm (keys G) := by
  let es := edges G
  change (es.flatMap (producerKeysAt G es)).Perm (es.flatMap (keysAt G es))
  have aux (l : List Edge) : (l.flatMap (producerKeysAt G es)).Perm (l.flatMap (keysAt G es)) := by
    induction l with
    | nil => exact .nil
    | cons e rest ih =>
      simp only [List.flatMap_cons]
      exact (List.filter_append_perm isArmKey (keysAt G es e)).append ih
  exact aux es

theorem producerKeys_nodup (G : Consts) : (producerKeys G).Nodup :=
  (producerKeys_perm G).nodup_iff.mpr (keys_nodup G)

theorem producerKeys_mem {G : Consts} (hT : G.WellFormedT) {k : ℕ} :
    k ∈ producerKeys G ↔ ∃ c, classRoot G k = some c :=
  (producerKeys_perm G).mem_iff.trans (mem_keys hT)

end Sarkozy.HistoricalRoots
