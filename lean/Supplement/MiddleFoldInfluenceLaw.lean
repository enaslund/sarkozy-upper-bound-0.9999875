module

public import Supplement.MiddleTwoFoldLaw
public import Sarkozy.Influence.Bridge
public import Sarkozy.Influence.PinPair

/-! Conditioning the folded row law on its middle pair is the same as
pinning its two middle graph vertices in the influence argument. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow.FoldInfluence

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.FiveType Sarkozy.BlockRows
  Sarkozy.Peyre

abbrev Vertex := Fin 3 × Fin 2

def chamber (j : Fin 3) : Finset Vertex := univ.filter fun v => v.1 = j

def pin {p : ℕ} (b : Fin 2 → ZMod p) (v : Vertex) : ZMod p := b v.2

variable {p : ℕ} [Fact p.Prime]

local notation "G" => Influence.ofLabellings (foldGraph (Fin 2))

theorem graph_nonempty (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty) :
    (Influence.injLabellings G p).Nonempty := by
  rwa [Influence.injLabellings_ofLabellings]

omit [Fact p.Prime] in
private theorem pin_iff (b : Fin 2 → ZMod p) (ω : Vertex → ZMod p) :
    Influence.pinEvent (chamber 1) (pin b) ω ↔ curryObj ω 1 = b := by
  constructor
  · intro h
    funext i
    exact h (1,i) (by simp [chamber])
  · rintro h ⟨j,i⟩ hv
    obtain rfl : j = 1 := (mem_filter.mp hv).2
    exact congrFun h i

/-- Unnormalized joint moments of the two outer observations in the pinned fibre. -/
private theorem pin_sum (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (b : Fin 2 → ZMod p) (hi : (Influence.injLabellings G p).Nonempty)
    (φ : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → ℝ) :
    (Influence.graphLaw G p hi).expect
      (fun ω => ind (Influence.pinEvent (chamber 1) (pin b)) ω * φ (curryObj ω 0) (curryObj ω 2)) =
      ∑ x, ∑ y, (primeLaw p (foldGraph (Fin 2)) hF).weight ![x,b,y] * φ x y := by
  rw [Influence.graphLaw_ofLabellings _ hi hF]
  let μ := Labellings.graphLaw (foldGraph (Fin 2)) hF
  let H := fun ω : Fin 3 → Fin 2 → ZMod p => if ω 1 = b then φ (ω 0) (ω 2) else 0
  calc _ = (objLaw μ).expect H := by
             rw [expect_objLaw]
             apply μ.expect_congr
             intro ω
             by_cases h : curryObj ω 1 = b <;> simp [H, ind, pin_iff, h]
       _ = _ := by
             unfold FiniteLaw.expect
             simp only [H, mul_ite, mul_zero]
             rw [← sum_filter, sum_fiber_one]
             rfl

private theorem pin_prob (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (b : Fin 2 → ZMod p) (hi : (Influence.injLabellings G p).Nonempty) :
    prob (Influence.graphLaw G p hi) (Influence.pinEvent (chamber 1) (pin b)) =
      (nuOf (primeLaw p (foldGraph (Fin 2)) hF)).weight b := by
  simpa only [prob, mul_one, sum_sum_weight_mid] using pin_sum hF b hi (fun _ _ => 1)

theorem pin_pos (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (b : Fin 2 → ZMod p) (hb : (nuOf (primeLaw p (foldGraph (Fin 2)) hF)).weight b ≠ 0)
    (hi : (Influence.injLabellings G p).Nonempty) :
    0 < prob (Influence.graphLaw G p hi) (Influence.pinEvent (chamber 1) (pin b)) := by
  rw [pin_prob hF b hi]
  exact lt_of_le_of_ne ((nuOf (primeLaw p (foldGraph (Fin 2)) hF)).nonneg b) hb.symm

omit [Fact p.Prime] in
private theorem level (j : Fin 3) (ω ω' : Vertex → ZMod p) :
    curryObj ω j = curryObj ω' j ↔ (fun v : chamber j => ω v) = (fun v : chamber j => ω' v) := by
  constructor
  · intro h
    funext v
    obtain ⟨⟨k,i⟩,hk⟩ := v
    obtain rfl : k = j := (mem_filter.mp hk).2
    exact congrFun h i
  · intro h
    funext i
    exact congrFun h ⟨(j,i),by simp [chamber]⟩

/-- The two maximal correlations in the row certificate and the pinned
influence estimate coincide for the actual observations and probability laws. -/
theorem corr_eq (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty)
    (b : Fin 2 → ZMod p) (hb : (nuOf (primeLaw p (foldGraph (Fin 2)) hF)).weight b ≠ 0)
    (hi : (Influence.injLabellings G p).Nonempty)
    (hpin : 0 < prob (Influence.graphLaw G p hi) (Influence.pinEvent (chamber 1) (pin b))) :
    maxCorr (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) b) Prod.fst Prod.snd =
      maxCorr (Peyre.condLaw (Influence.graphLaw G p hi) (Influence.pinEvent (chamber 1) (pin b)) hpin)
        (fun ω (v : chamber 0) => ω v) (fun ω (v : chamber 2) => ω v) := by
  let ν := Peyre.condLaw (Influence.graphLaw G p hi) (Influence.pinEvent (chamber 1) (pin b)) hpin
  calc _ = maxCorr ν (fun ω => curryObj ω 0) (fun ω => curryObj ω 2) := by
             apply Influence.maxCorr_congr_joint
             intro φ
             rw [show ν = Peyre.condLaw _ _ _ from rfl, cond_expect, pin_sum hF b hi φ, pin_prob hF b hi]
             unfold FiniteLaw.expect
             rw [Fintype.sum_prod_type]
             change (∑ x, ∑ y, (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) b).weight (x,y) *
               φ x y) = _
             simp_rw [BlockRows.condLaw_weight _ hb, div_mul_eq_mul_div]
             rw [sum_div]
             apply sum_congr rfl
             intro x _
             rw [sum_div]
       _ = _ := maxCorr_congr ν (level 0) (level 2)

end Sarkozy.RecordInduction.MiddleRow.FoldInfluence
