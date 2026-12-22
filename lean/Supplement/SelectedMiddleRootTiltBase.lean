module

public import Supplement.SelectedMiddleRootTiltNormalization
public import Supplement.SelectedMiddleL21Positive

/-! The base kernel of the individual-square layer expansion is positive on
the physical half. Consequently the signed lower bound needs only the part
of the raw kernel carrying old cross edges or deleted coincidences. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.PartV Sarkozy.RecordInduction.Selected

variable {p : ℕ} [Fact p.Prime]

def slot (i : ZMod 6) : L21.Half := ⟨(i,0),(BlockAdapter.mem_layerHalf _ _).2 rfl⟩

omit [Fact p.Prime] in
theorem glue_eq_join (x y : L21.Half → ZMod p) :
    L21.cut.glue x y = joinLayer (x ∘ slot) (y ∘ slot) := by
  funext ⟨i,s⟩
  fin_cases i <;> fin_cases s <;> rfl

/-- Reflection in the two opposite selected bases exchanges the two components
of the layer half while preserving their directed edges. -/
private def reflect (j : Fin 3) (v : L21.Half) : L21.Half :=
  slot (2*(j.val : ZMod 6)+3-v.val.1)

private theorem reflect_inv : ∀ j v, reflect j (reflect j v) = v := by decide +kernel

private def flip (j : Fin 3) : L21.Half ≃ L21.Half where
  toFun := reflect j
  invFun := reflect j
  left_inv := reflect_inv j
  right_inv := reflect_inv j

private theorem reflect_auto : ∀ j,IsAutomorphism L21.cut.halfGraph (flip j) := by
  unfold IsAutomorphism
  decide +kernel

/-- The ordered pair selected for each score is exactly uniform on distinct
field labels under the induced physical half law. -/
theorem selected_pair_marginal (h3 : p % 4 = 3)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (j : Fin 3) (g : ZMod p×ZMod p → ℝ) :
    (L21.cut.halfLaw hn).expect (fun x => g (x (slot j.val),x (slot (j.val+3)))) =
    (∑ y ∈ distinctPairs (ZMod p),g y)/((distinctPairs (ZMod p)).card:ℝ) := by
  have h₁ : ∀ k : Fin 3,slot (k.val:ZMod 6) ≠ slot (k.val+3) := by decide +kernel
  have h₂ : ∀ k : Fin 3,flip k (slot k.val)=slot (k.val+3) ∧ flip k (slot (k.val+3))=slot k.val := by decide +kernel
  exact graphLaw_pair_marginal (JointRows.PaleyGauss.chi_neg_one h3) L21.cut.halfGraph
    (L21.cut.half_nonempty hn) (h₁ j) (flip j) (reflect_auto j) (h₂ j).1 (h₂ j).2 g

noncomputable def base (u : ℚ) (x y : L21.Half → ZMod p) : ℝ :=
  individualWeight p u (L21.cut.glue x y)

/-- The constant, linear-score, and squared-score summands all have nonnegative
quadratic form, including for arbitrary physical half test functions. -/
theorem base_psd (u : ℚ) (hu : 0 ≤ u) (μ : FiniteLaw (L21.Half → ZMod p)) (f : (L21.Half → ZMod p) → ℝ) :
    0 ≤ kernelForm μ μ (base u) f f := by
  let c (x : L21.Half → ZMod p) := μ.weight x*f x
  let H (j : Fin 3) (x y : L21.Half → ZMod p) := layerScore j (x ∘ slot) (y ∘ slot)
  have hu' : 0 ≤ (u:ℝ) := by exact_mod_cast hu
  have hj (j : Fin 3) :
      0 ≤ ∑ x,∑ y,c x*c y*(1+(u:ℝ)*H j x y)^2 := by
    have h₁ := layerScore_psd j univ (fun x : L21.Half → ZMod p => x ∘ slot) c
    have h₂ := layerScore_sq_psd j univ (fun x : L21.Half → ZMod p => x ∘ slot) c
    have e (x y) : c x*c y*(1+(u:ℝ)*H j x y)^2 =
        c x*c y + (2*(u:ℝ))*(c x*c y*H j x y) + (u:ℝ)^2*(c x*c y*(H j x y)^2) := by ring
    simp_rw [e,sum_add_distrib,← mul_sum]
    rw [← sum_mul,← sq]
    exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) h₁)) (mul_nonneg (sq_nonneg _) h₂)
  have e : kernelForm μ μ (base u) f f = (1/3:ℝ)*∑ j,∑ x,∑ y,c x*c y*(1+(u:ℝ)*H j x y)^2 := by
    change (∑ x,∑ y,μ.weight x*μ.weight y*f x*base u x y*f y) = _
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun j x => ∑ y,c x*c y*(1+(u:ℝ)*H j x y)^2),mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [base,glue_eq_join,individualWeight,rootScore_joinLayer,H,c,←mul_sum]
    ring
  rw [e]
  exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => hj j)

noncomputable def remainder (u : ℚ) (x y : L21.Half → ZMod p) : ℝ :=
  (2^L21.cut.crossPairs.card*L21.cut.cutK x y-1)*base u x y

theorem numerator_split (u : ℚ) (x y : L21.Half → ZMod p) :
    numerator (.individual u) x y = base u x y+remainder u x y := by
  unfold numerator remainder base weight
  ring

/-- Once the residual quadratic form has the contracted lower price, positivity
of the physical base and the certified mass give the selected lower cap. -/
theorem lower_of_remainder (i : Fin 33) {u : ℚ} (hu : root i = .individual u)
    (hp : pieceStart i ≤ p) (h3 : p % 4 = 3) (w : WeilBound (ZMod p))
    (hE : ∀ hn : (injLabellings (ZMod p) L21.cut.G).Nonempty, ∀ f : (L21.Half → ZMod p) → ℝ,
      let μ := L21.cut.halfLaw hn
      let q := 1/(p:ℝ)
      let r := (Real.sqrt (p:ℝ))⁻¹;
      -((params i .layer).g*r)*Recentering.nrm μ f^2 * (Layer.zI u q r*Layer.Zm q r) ≤
        kernelForm μ μ (remainder u) f f) : L21.Lower i p := by
  intro hn f
  let μ := L21.cut.halfLaw hn
  let N := numerator (p:=p) (.individual u)
  have hN (x y : L21.Half → ZMod p) : N x y = base u x y+remainder u x y := numerator_split u x y
  have hraw := selected_raw_mass i hu hp h3 w hn
  rw [hu] at hraw
  have hg : 0 ≤ ((params i .layer).g:ℝ) := (inflation i .layer).1
  have hn0 : 0 < kmass μ N := by
    rw [show kmass μ N = _ from numerator_mass (.individual u) hn]
    exact mul_pos (by positivity) (mul_pos (L21.cut.cutZ_pos hn) (expect_pos_of_pos _ (weight_pos p (.individual u))))
  rw [hu,← cutOp_eq_wKer]
  change _ ≤ kernelForm μ μ (Layer.cutOp μ N) f f
  unfold Layer.cutOp
  rw [Layer.kernelForm_div_const,le_div_iff₀ hn0]
  have hneg : 0 ≤ ((params i .layer).g:ℝ)*(Real.sqrt (p:ℝ))⁻¹ * Recentering.nrm μ f^2 := by positivity
  have hmass := mul_le_mul_of_nonpos_left hraw (neg_nonpos.mpr hneg)
  have hform : kernelForm μ μ N f f = kernelForm μ μ (base u) f f + kernelForm μ μ (remainder u) f f := by
    rw [show N = _ from funext fun x => funext fun y => hN x y,Layer.kernelForm_add_kernel]
  rw [hform]
  have h := hE hn f
  simp only [one_div] at hraw hmass h
  rw [neg_mul] at h ⊢
  exact (hmass.trans h).trans (le_add_of_nonneg_left (base_psd u (individual_parameters i hu).1 μ f))

end Sarkozy.RecordInduction.MiddleRoot.Tilt
