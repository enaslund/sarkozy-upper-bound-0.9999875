module

public import Supplement.SelectedMiddleRootTiltFrames

/-! Centered bound for the complete base kernel of an individual-square layer root. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime]

/-- The sharp base estimate in the layer proposition, on the physical half-space.
Centering the first test function already removes the constant term. -/
theorem base_centered (d : Target.FourCycle) (h3 : p % 4 = 3) (u : ℚ) (hu : 0 ≤ u)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (f g : (L21.Half → ZMod p) → ℝ) (hf : (L21.cut.halfLaw hn).expect f = 0) :
    let μ := L21.cut.halfLaw hn
    let q := 1/(p:ℝ)
    let r := 1/Real.sqrt (p:ℝ)
    |kernelForm μ μ (base u) f g| ≤ (2*(u:ℝ)*r+(u:ℝ)^2*Layer.c0 q*q)*nrm μ f*nrm μ g := by
  let μ := L21.cut.halfLaw hn
  let q := 1/(p:ℝ)
  let r := 1/Real.sqrt (p:ℝ)
  let A := (2*(u:ℝ)*r+(u:ℝ)^2*Layer.c0 q*q)*nrm μ f*nrm μ g
  let K (j : Fin 3) (x y : L21.Half → ZMod p) := (1+(u:ℝ)*score j x y)^2
  have hu' : 0 ≤ (u:ℝ) := by exact_mod_cast hu
  have hK (j : Fin 3) : |kernelForm μ μ (K j) f g| ≤ A := by
    have e : K j = fun x y => 1*(1:ℝ)+(2*(u:ℝ))*score j x y+(u:ℝ)^2*(score j x y)^2 :=
      funext fun x => funext fun y => by dsimp only [K]; ring
    rw [e,kernelForm_lin3,Layer.kernelForm_const_one,hf,zero_mul,mul_zero,zero_add]
    calc _ ≤ |2*(u:ℝ)| * |kernelForm μ μ (score j) f g| +
            |(u:ℝ)^2| * |kernelForm μ μ (fun x y => score j x y^2) f g| :=
              (abs_add_le _ _).trans_eq (congrArg₂ (fun a b : ℝ => a+b) (abs_mul _ _) (abs_mul _ _))
         _ ≤ 2*(u:ℝ)*(r*nrm μ f*nrm μ g)+(u:ℝ)^2*(Layer.c0 q*q*nrm μ f*nrm μ g) := by
              rw [abs_of_nonneg (by positivity : 0≤2*(u:ℝ)),abs_of_nonneg (sq_nonneg (u:ℝ))]
              exact add_le_add (mul_le_mul_of_nonneg_left (score_bound h3 hn j f g) (by positivity))
                (mul_le_mul_of_nonneg_left (score_square_bound d h3 hn j f g hf) (sq_nonneg _))
         _ = _ := by dsimp only [A]; ring
  have hbase : base (p:=p) u = fun x y => (1/3:ℝ)*(K 0 x y+K 1 x y+K 2 x y) := by
    funext x y
    simp only [base,PartV.individualWeight,Fin.sum_univ_three,K,score_eq]
  dsimp only
  rw [hbase,kernelForm_smul,Layer.kernelForm_add_kernel,Layer.kernelForm_add_kernel,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ)≤1/3)]
  have hs := (abs_add_le (kernelForm μ μ (K 0) f g + kernelForm μ μ (K 1) f g)
    (kernelForm μ μ (K 2) f g)).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hK 0) (hK 1))) (hK 2))
  change (1/3:ℝ)*_ ≤ A
  linarith only [hs]

end Sarkozy.RecordInduction.MiddleRoot.Tilt
