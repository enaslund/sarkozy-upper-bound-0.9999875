module

public import Supplement.PhysicalUpperSoftNineTreeSound
public import Supplement.PhysicalUpperSoftNineStarSets
public import Supplement.PhysicalUpperSoftNineTreeDD10
public import Supplement.PhysicalUpperSoftNineTreeDD11
public import Supplement.PhysicalUpperSoftNineTreeDD12
public import Supplement.PhysicalUpperSoftNineTreeDD20
public import Supplement.PhysicalUpperSoftNineTreeDD21
public import Supplement.PhysicalUpperSoftNineTreeDD22
public import Supplement.PhysicalUpperSoftNineTreeDDOld
public import Supplement.PhysicalUpperSoftNineTreeDS10
public import Supplement.PhysicalUpperSoftNineTreeDS11
public import Supplement.PhysicalUpperSoftNineTreeDS20
public import Supplement.PhysicalUpperSoftNineTreeDS21
public import Supplement.PhysicalUpperSoftNineTreeDSOld
public import Supplement.PhysicalUpperSoftNineTreeSD00
public import Supplement.PhysicalUpperSoftNineTreeSD01
public import Supplement.PhysicalUpperSoftNineTreeSD02
public import Supplement.PhysicalUpperSoftNineTreeSD10
public import Supplement.PhysicalUpperSoftNineTreeSD11
public import Supplement.PhysicalUpperSoftNineTreeSD12
public import Supplement.PhysicalUpperSoftNineTreeSDOld

/-! The weighted nonstar bilinear bound for both physical kernels of every
changed nine-label record. Each price is checked on the actual support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts
open Sarkozy.UpperComparison

def oldPrice (k : Fin 3) : ℕ := ![9041,1772,1730] k
def newPrice (k : Fin 3) : ℕ := ![6536,2037,1358] k

private def PricedTree (k : Fin 3) (D : Coeff) (n : ℕ) : Prop :=
  ∃ t : Tree, t.check k D (occupied D) ∅ ∅=true ∧ 101*t.price≤10000*n

private theorem old_tree (k : Fin 3) : PricedTree k (old k) (oldPrice k) := by
  fin_cases k
  · exact ⟨DDOld.tree,DDOld.checked,by rw [DDOld.total]; decide +kernel⟩
  · exact ⟨DSOld.tree,DSOld.checked,by rw [DSOld.total]; decide +kernel⟩
  · exact ⟨SDOld.tree,SDOld.checked,by rw [SDOld.total]; decide +kernel⟩

private theorem new_tree (k : Fin 3) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) : PricedTree k (new φ) (newPrice k) := by
  fin_cases k
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 3 at b
    fin_cases a <;> fin_cases b
    · exfalso; revert hc; decide +kernel
    · exfalso; revert hc; decide +kernel
    · exfalso; revert hc; decide +kernel
    · exact ⟨DD10.tree,DD10.checked,by rw [DD10.total]; decide +kernel⟩
    · exact ⟨DD11.tree,DD11.checked,by rw [DD11.total]; decide +kernel⟩
    · exact ⟨DD12.tree,DD12.checked,by rw [DD12.total]; decide +kernel⟩
    · exact ⟨DD20.tree,DD20.checked,by rw [DD20.total]; decide +kernel⟩
    · exact ⟨DD21.tree,DD21.checked,by rw [DD21.total]; decide +kernel⟩
    · exact ⟨DD22.tree,DD22.checked,by rw [DD22.total]; decide +kernel⟩
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 2 at b
    fin_cases a <;> fin_cases b
    · exfalso; revert hc; decide +kernel
    · exfalso; revert hc; decide +kernel
    · exact ⟨DS10.tree,DS10.checked,by rw [DS10.total]; decide +kernel⟩
    · exact ⟨DS11.tree,DS11.checked,by rw [DS11.total]; decide +kernel⟩
    · exact ⟨DS20.tree,DS20.checked,by rw [DS20.total]; decide +kernel⟩
    · exact ⟨DS21.tree,DS21.checked,by rw [DS21.total]; decide +kernel⟩
  · rcases φ with ⟨a,b⟩
    change Fin 2 at a
    change Fin 3 at b
    fin_cases a <;> fin_cases b
    · exact ⟨SD00.tree,SD00.checked,by rw [SD00.total]; decide +kernel⟩
    · exact ⟨SD01.tree,SD01.checked,by rw [SD01.total]; decide +kernel⟩
    · exact ⟨SD02.tree,SD02.checked,by rw [SD02.total]; decide +kernel⟩
    · exact ⟨SD10.tree,SD10.checked,by rw [SD10.total]; decide +kernel⟩
    · exact ⟨SD11.tree,SD11.checked,by rw [SD11.total]; decide +kernel⟩
    · exact ⟨SD12.tree,SD12.checked,by rw [SD12.total]; decide +kernel⟩

private theorem loop_free (k : Fin 3) (φ : Pat (st k)) : (∀ i,old k i i=0) ∧ (∀ i,new φ i i=0) := by
  fin_cases k
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 3 at b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 2 at b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · rcases φ with ⟨a,b⟩
    change Fin 2 at a
    change Fin 3 at b
    fin_cases a <;> fin_cases b <;> decide +kernel

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

private theorem physical_form (hp : 2^47≤p) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (D : Coeff) {a n : ℕ}
    (geo : collGeometry k D a) (loops : ∀ i,D i i=0) (pt : PricedTree k D n)
    (f g : (I → ZMod p) → ℝ) :
    |kernelForm (halfLaw hn) (halfLaw hn) (nonstarSum D) f g| ≤ (n/p:ℝ)*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  obtain ⟨t,checked,budget⟩ := pt
  have fam : family (occupied D) ∅ ∅=nonstarSets D := by
    rw [nonstarSets_eq]
    unfold family
    ext S
    simp [nonstars,mem_cls]
  have bound := t.sound hn hp w h4 D geo loops ∅ ∅ ⟨empty_subset _,empty_subset _,disjoint_empty_left _⟩ checked f g
  rw [fam] at bound
  apply bound.trans
  have price : 101*(t.price:ℝ)≤10000*(n:ℝ) := by exact_mod_cast budget
  gcongr <;> first | exact nrm_nonneg .. | linarith

theorem physical_nonstar_prices (hp : 2^47≤p) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) (f g : (I → ZMod p) → ℝ) :
    |kernelForm (halfLaw hn) (halfLaw hn) (nonstarSum (old k)) f g| ≤ (oldPrice k/p:ℝ)*nrm (halfLaw hn) f*nrm (halfLaw hn) g ∧
    |kernelForm (halfLaw hn) (halfLaw hn) (nonstarSum (new φ)) f g| ≤ (newPrice k/p:ℝ)*nrm (halfLaw hn) f*nrm (halfLaw hn) g :=
  ⟨physical_form hp w h4 hn _ (old_collision_geometry k) (loop_free k φ).1 (old_tree k) f g,
   physical_form hp w h4 hn _ (new_collision_geometry k φ hc) (loop_free k φ).2 (new_tree k φ hc) f g⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Grouped
