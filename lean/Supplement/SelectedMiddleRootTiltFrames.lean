module

public import Supplement.SelectedMiddleRootTiltBase
public import Sarkozy.Cuts.FeatureComposition
public import Sarkozy.PositiveRoots.Chamber
public import Sarkozy.PositiveRoots.SquareL20
public import Sarkozy.PartV.KernelErrorSupport

/-! The physical one-score and squared-score bounds in the centered base kernel
of the weighted layer cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime]

def labels (j : Fin 3) (x : L21.Half → ZMod p) : ZMod p×ZMod p :=
  (x (slot j.val),x (slot (j.val+3)))

noncomputable def score (j : Fin 3) (x y : L21.Half → ZMod p) : ℝ :=
  pairScore (labels j x) (labels j y)

theorem score_eq (j : Fin 3) (x y : L21.Half → ZMod p) : score j x y = PartV.rootScore p j (L21.cut.glue x y) := by
  rw [glue_eq_join,rootScore_joinLayer]
  rfl

private theorem gram_price {X Y : Type*} [Fintype X] [Fintype Y] (μ : FiniteLaw X) (ν : FiniteLaw Y)
    (A : X → Y → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ G : Y → ℝ, μ.expect (fun x => ip ν (A x) G^2) ≤ a*nrm ν G^2) (f g : X → ℝ) :
    |kernelForm μ μ (fun x y => ip ν (A x) (A y)) f g| ≤ a*nrm μ f*nrm μ g := by
  have hA (G : Y → ℝ) : nrm μ (recOp ν A G) ≤ Real.sqrt a*nrm ν G := by
    apply (abs_le_of_sq_le_sq' _ (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _ _))).2
    rw [nrm_sq_expect,mul_pow,Real.sq_sqrt ha]
    exact h G
  have hK := nrm_featureComposition μ μ ν A A (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hA hA g
  rw [Real.mul_self_sqrt ha] at hK
  rw [kernelForm_apply]
  calc _ ≤ nrm μ f * nrm μ (recOp μ (fun x y => ip ν (A x) (A y)) g) := abs_ip_le μ _ _
       _ ≤ nrm μ f * (a*nrm μ g) := mul_le_mul_of_nonneg_left hK (nrm_nonneg _ _)
       _ = _ := by ring

private theorem one_map (h3 : p % 4 = 3) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (j : Fin 3) (G : ZMod p → ℝ) :
    (L21.cut.halfLaw hn).expect (fun x => ip (FiniteLaw.uniform (ZMod p)) (psiP (labels j x)) G^2) ≤
      (1/(p:ℝ))*nrm (FiniteLaw.uniform (ZMod p)) G^2 := by
  unfold labels
  rw [selected_pair_marginal h3 hn j (fun y => ip (FiniteLaw.uniform (ZMod p)) (psiP y) G^2)]
  simp only [ip,FiniteLaw.expect_uniform,ZMod.card,nrm_sq_expect,card_distinctPairs]
  have h := SecondOrder.raw_pair_distinct (by omega : p ≠ 2) G
  simp only [div_eq_mul_inv,mul_comm _ ((p:ℝ)⁻¹),mul_comm _ (((p:ℝ)*(p-1))⁻¹),mul_one] at h ⊢
  exact h

private theorem two_map (d : Target.FourCycle) (h3 : p % 4 = 3)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (j : Fin 3) (G : ZMod p×ZMod p → ℝ) :
    (L21.cut.halfLaw hn).expect (fun x => ip (FiniteLaw.uniform (ZMod p×ZMod p)) (rhoV (labels j x)) G^2) ≤
      (Layer.c0 (1/(p:ℝ))*(1/(p:ℝ))^2)*nrm (FiniteLaw.uniform (ZMod p×ZMod p)) G^2 := by
  let φ (y : ZMod p×ZMod p) := ip (FiniteLaw.uniform (ZMod p×ZMod p)) (rhoV y) G^2
  let _ : Nonempty (L20Cap.PairT (ZMod p)) := ⟨⟨(0,1),zero_ne_one⟩⟩
  change (L21.cut.halfLaw hn).expect (fun x => φ (x (slot j.val),x (slot (j.val+3)))) ≤ _
  rw [selected_pair_marginal h3 hn j φ,← pairLaw_sum (F:=ZMod p) φ,← card_PairT_eq]
  simpa only [φ,L20Cap.pairLaw,FiniteLaw.expect_uniform,Layer.c0] using pair_residual_map d (by omega) G

theorem score_bound (h3 : p % 4 = 3) (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty)
    (j : Fin 3) (f g : (L21.Half → ZMod p) → ℝ) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (score j) f g| ≤ (1/Real.sqrt (p:ℝ))*nrm μ f*nrm μ g := by
  let μ := L21.cut.halfLaw hn
  let ν := FiniteLaw.uniform (ZMod p)
  let A (x : L21.Half → ZMod p) := psiP (labels j x)
  have hpos : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs := Real.sqrt_pos.mpr hpos
  have he : score (p:=p) j = fun x y => Real.sqrt (p:ℝ)*ip ν (A x) (A y) := by
    funext x y
    unfold score pairScore ip
    rw [FiniteLaw.expect_uniform,ZMod.card]
    dsimp only [A]
    field_simp
    rw [Real.sq_sqrt hpos.le]
  dsimp only
  rw [he,kernelForm_smul,abs_mul,abs_of_pos hs]
  have h := gram_price μ ν A (by positivity : 0 ≤ 1/(p:ℝ)) (one_map h3 hn j) f g
  calc _ ≤ Real.sqrt (p:ℝ)*((1/(p:ℝ))*nrm μ f*nrm μ g) := mul_le_mul_of_nonneg_left h hs.le
       _ = _ := by field_simp; rw [Real.sq_sqrt hpos.le]

theorem score_square_bound (d : Target.FourCycle) (h3 : p % 4 = 3)
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (j : Fin 3)
    (f g : (L21.Half → ZMod p) → ℝ) (hf : (L21.cut.halfLaw hn).expect f = 0) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y => score j x y^2) f g| ≤ Layer.c0 (1/(p:ℝ))*(1/(p:ℝ))*nrm μ f*nrm μ g := by
  let μ := L21.cut.halfLaw hn
  let ν := FiniteLaw.uniform (ZMod p×ZMod p)
  let A (x : L21.Half → ZMod p) := rhoV (labels j x)
  let q := 1/(p:ℝ)
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : (0:ℝ) < p := lt_trans zero_lt_one hp1
  have hq1 : 0 < 1-q := sub_pos.mpr ((div_lt_one hpos).2 hp1)
  have hprice : 0 ≤ Layer.c0 q*q^2 := by dsimp only [Layer.c0]; positivity
  have hx (x : L21.Half → ZMod p) (hz : μ.weight x ≠ 0) : (labels j x).1 ≠ (labels j x).2 :=
    (Spectral.injective_of_halfLaw_ne_zero L21.cut hn hz).ne
      ((by decide +kernel : ∀ k : Fin 3,slot k.val ≠ slot (k.val+3)) j)
  have he := PartV.CoherentDictionary.kernelForm_congr_support μ (fun x y => score j x y^2)
    (fun x y => (1-2/(p:ℝ))^2*(1:ℝ) + (p:ℝ)*ip ν (A x) (A y)) (fun x y hx' hy' => by
      have h := pairScore_sq_sub (hx x hx') (hx y hy')
      rw [ZMod.card] at h
      simpa only [score,ν,A,mul_one] using (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)) f g
  dsimp only
  rw [he,Layer.kernelForm_add_kernel,kernelForm_smul,kernelForm_smul,Layer.kernelForm_const_one,hf,
    zero_mul,mul_zero,zero_add,abs_mul,abs_of_pos hpos]
  have h := gram_price μ ν A hprice (two_map d h3 hn j) f g
  calc _ ≤ (p:ℝ)*(Layer.c0 q*q^2*nrm μ f*nrm μ g) := mul_le_mul_of_nonneg_left h hpos.le
       _ = _ := by dsimp only [q,μ]; field_simp

end Sarkozy.RecordInduction.MiddleRoot.Tilt
