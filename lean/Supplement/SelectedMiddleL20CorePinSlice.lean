module

public import Supplement.SelectedMiddleL20CorePinFull
public import Supplement.SelectedMiddleL20MixedPinSwap
public import Supplement.SelectedMiddleL20PrivatePinPrice

/-! Two core pins can leave different admissible-core laws on the two
halves. Use the mixed swapped-rectangle estimate on those exact laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime]

noncomputable def incident (i : Fin 4) (t : ZMod p) (b : PairT (ZMod p)) :=
  (1+sgn i*chi (b.val.1-t))*(1+sgn i*chi (b.val.2-t))

theorem incident_bound (i : Fin 4) (t : ZMod p) (b : PairT (ZMod p)) : |incident i t b|≤4 := by
  have hsg : |sgn i|=1 := by fin_cases i <;> norm_num [sgn]
  have h (z : ZMod p) : |1+sgn i*chi (z-t)|≤2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,hsg,one_mul,abs_one]
    linarith only [L20Cap.abs_chi_le_one (z-t)]
  rw [incident,abs_mul]
  exact (mul_le_mul (h _) (h _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

noncomputable def difference (i j : Fin 4) (t : ZMod p) (x y : Full p) :=
  (incident j t x.2*incident i t y.2)*(rectangleKernel i x.1 y.2*rectangleKernel j y.1 x.2-1)

theorem at_pin (i j : Fin 4) (t : ZMod p) (x y : Full p) (hx : x.1.val i=t) (hy : y.1.val j=t) :
    Ksoft x y-incident j t x.2*incident i t y.2=difference i j t x y := by
  rw [Ksoft,rectangle i x.1 y.2,rectangle j y.1 x.2,hx,hy]
  unfold difference rectangleKernel incident; ring

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def sliceLaw (h3 : p%4=3) (i : Fin 4) (t : ZMod p) := (pinned h3 i t).product (pairLaw (F:=ZMod p))

theorem slice (h3 : p%4=3) (h7 : 7<p) (four : Target.FourCycle) (i j : Fin 4) (t : ZMod p) (f g : Full p→ℝ) :
    |kernelForm (sliceLaw h3 i t) (sliceLaw h3 j t) (difference i j t) f g|≤
      16*(2*delta p+delta p^2)*nrm (sliceLaw h3 i t) f*nrm (sliceLaw h3 j t) g := by
  let K := fun (i : Fin 4) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) => rectangleKernel i C b-1
  let D := fun x y : Full p => (1+K i x.1 y.2)*(1+K j y.1 x.2)-1
  let A (x : Full p) := incident j t x.2
  let B (y : Full p) := incident i t y.2
  let α := sliceLaw h3 i t
  let γ := sliceLaw h3 j t
  have hd : 0≤delta p := by unfold delta densityFactor Stars.r; positivity
  have hq : 0≤2*delta p+delta p^2 := by positivity
  have eq : kernelForm α γ (difference i j t) f g=kernelForm α γ D (fun x => A x*f x) (fun y => B y*g y) := by
    simp only [kernelForm,LinearMap.mk₂_apply]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    dsimp only [difference,D,K,A,B]; ring
  have H := mixed_swapped_error (pinned h3 i t) (pinned h3 j t) pairLaw (K i) (K j) hd
    (physical h3 h7 four i t) (physical h3 h7 four j t) (fun x => A x*f x) (fun y => B y*g y)
  rw [eq]; apply H.trans
  calc
    _ ≤ ((2*delta p+delta p^2)*(4*nrm α f))*(4*nrm γ g) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (nrm_mul_le α A f (by norm_num) (fun x => incident_bound j t x.2)) hq)
        (nrm_mul_le γ B g (by norm_num) (fun y => incident_bound i t y.2)) (nrm_nonneg _ _)
        (mul_nonneg hq (mul_nonneg (by norm_num) (nrm_nonneg _ _)))
    _ = _ := by dsimp only [α,γ]; ring

/-- Disintegration of the true admissible core, at any coordinate. -/
theorem disintegrate (h3 : p%4=3) (i : Fin 4) (f : Full p→ℝ) :
    (fullLaw p).expect f=(fieldLaw p).expect (fun t => (sliceLaw h3 i t).expect f) := by
  have eg (g : CoreT (ZMod p)→ℝ) :
      coreLaw.expect g=(fieldLaw p).expect (fun t => (pinned h3 i t).expect g) := by
    simp only [pinned,L20Cap.condLaw_expect,pin_mass h3,inv_inv]
    rw [FiniteLaw.expect_const_mul,Cuts.expect_comm,←FiniteLaw.expect_const_mul]
    apply FiniteLaw.expect_congr; intro C
    have he (t : ZMod p) : (if C.val i=t then (1:ℝ) else 0)*g C=(if C.val i=t then g C else 0) := by split_ifs <;> simp
    rw [FiniteLaw.expect_congr _ he,fieldLaw,uniform_diagonal_const,ZMod.card]
    have h : (p:ℝ)≠0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
    field_simp
  rw [PrivatePin.fullLaw,FiniteLaw.expect_product,eg]
  simp only [sliceLaw,FiniteLaw.expect_product]

theorem slice_congr (h3 : p%4=3) (i : Fin 4) (t : ZMod p) {f g : Full p→ℝ}
    (h : ∀ x,x.1.val i=t → f x=g x) : (sliceLaw h3 i t).expect f=(sliceLaw h3 i t).expect g := by
  simp only [sliceLaw,FiniteLaw.expect_product,pinned,L20Cap.condLaw_expect]
  congr 1
  apply FiniteLaw.expect_congr; intro C
  by_cases he : C.val i=t
  · simp only [he,↓reduceIte,one_mul]
    exact FiniteLaw.expect_congr _ (fun b => h (C,b) he)
  · simp only [he,↓reduceIte,zero_mul]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
