module

public import Supplement.ClosingRoutes

/-! The allocation interface and the joint energy inequality have the
same logical strength. A singleton allocation may use the whole mean
energy for its sole entry. The definition therefore imposes no
identification of the entries with particular diagonal laws. -/

@[expose] public section

open Filter Finset
open scoped Topology BigOperators

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame Sarkozy.Comparison
open Sarkozy.TheoremCBlock.ComparisonData

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ i, NeZero (m₀ i)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {J : ℕ → Type} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)] {p : ∀ L, J L → ℕ}
  [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {E : Type} [Fintype E] [DecidableEq E]
  {D : TheoremCBlock.ComparisonData decay m₀ blk p pr h E} {H : ℝ}

/-- The whole mean energy can be used as a single shared entry. The comparison
and mean coefficients are both one, so its residual coefficient vanishes. -/
noncomputable def jointAllocation_of_jointBound (hjoint : JointBound D H) : JointAllocation D H := by
  let Z (L : ℕ) (A : Finset ℤ) (_ : Unit) :=
    (energyMean (blockLift m₀ blk p) D.ME.ML L A + energyMean (blockLift m₀ blk p) D.ME.MR L A)/2
  refine {
    ι := fun _ => Unit
    Z := Z
    c := fun _ _ => 1
    b := fun _ _ => 1
    κ := 2 ^ Fintype.card E * H - 1
    m₁ := 0
    u := fun _ _ => 0
    v := fun _ _ => 0
    resid_nonneg := fun _ _ => le_rfl
    gate := by simp
    comparison := ?_
    mean := ?_
    upper := ?_
  }
  · obtain ⟨ε,hε,c,hc,hjoint⟩ := hjoint
    refine ⟨ε,hε,c,hc,?_⟩
    filter_upwards [hjoint] with L hL
    intro C hC hind A hA hY
    have hphys := hL C hC hind A hA hY
    simp only [Fintype.sum_unique, one_mul, Z]
    linarith
  · refine ⟨fun _ => 0, tendsto_const_nhds, 0, le_rfl, ?_⟩
    exact Eventually.of_forall (fun _ _ _ _ _ _ _ => by simp [Z, remainder])
  · refine ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds, 0, 0, le_rfl, ?_, Z, ?_, ?_⟩
    · simp
    · exact Eventually.of_forall (fun _ _ _ _ _ _ _ => by simp)
    · exact Eventually.of_forall (fun _ _ _ _ _ _ _ => by simp [remainder])

/-- In particular, existence of an allocation on the selected physical
comparison family is exactly its joint comparison-and-mean estimate. -/
theorem nonempty_jointAllocation_iff_jointBound :
    Nonempty (JointAllocation D H) ↔ JointBound D H :=
  ⟨fun ⟨a⟩ => a.jointBound, fun h => ⟨jointAllocation_of_jointBound h⟩⟩

end Sarkozy.RecordInduction.BlockClosing
