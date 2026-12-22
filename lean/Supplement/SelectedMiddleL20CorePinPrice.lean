module

public import Supplement.SelectedMiddleL20CorePinSlice

/-! The sixteen full core pins may be replaced by the constant core-pin
incidence kernels at the published E_pin price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel Sarkozy.L20Cap
open PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime]

noncomputable def residual (i j : Fin 4) (x y : Full p) :=
  let t := x.1.val i
  if t=y.1.val j then Ksoft x y-incident j t x.2*incident i t y.2 else 0

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem residual_form (h3 : p%4=3) (i j : Fin 4) (f g : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (residual i j) f g=(p:ℝ)⁻¹*(fieldLaw p).expect
      (fun t => kernelForm (sliceLaw h3 i t) (sliceLaw h3 j t) (difference i j t) f g) := by
  rw [kernelForm_apply,disintegrate h3 i,←FiniteLaw.expect_const_mul]
  apply FiniteLaw.expect_congr; intro t
  rw [kernelForm_apply,←FiniteLaw.expect_const_mul]
  apply slice_congr; intro x hx
  rw [disintegrate h3 j]
  let inner := (sliceLaw h3 j t).expect (fun y => difference i j t x y*g y)
  have hinner (w : ZMod p) : (sliceLaw h3 j w).expect (fun y => residual i j x y*g y)=if t=w then inner else 0 := by
    by_cases hw : t=w
    · subst w; rw [ite_eq_left rfl]; apply slice_congr; intro y hy
      rw [residual,hx,hy,ite_eq_left rfl,at_pin i j t x y hx hy]
    · rw [ite_eq_right hw,←FiniteLaw.expect_const (sliceLaw h3 j w) 0]
      apply slice_congr; intro y hy
      rw [residual,hx,hy,ite_eq_right hw,zero_mul]
  rw [FiniteLaw.expect_congr _ hinner]
  change f x*(FiniteLaw.uniform (ZMod p)).expect (fun w => if t=w then inner else 0)=_
  rw [uniform_diagonal_const,ZMod.card]; dsimp only [inner]; ring

theorem norm_disintegrate (h3 : p%4=3) (i : Fin 4) (f : Full p→ℝ) :
    nrm (fieldLaw p) (fun t => nrm (sliceLaw h3 i t) f)=nrm (fullLaw p) f := by
  apply (sq_eq_sq₀ (nrm_nonneg _ _) (nrm_nonneg _ _)).mp
  rw [nrm_sq_expect,nrm_sq_expect,disintegrate h3 i]
  exact FiniteLaw.expect_congr _ (fun t => nrm_sq_expect _ _)

theorem single_price (h3 : p%4=3) (h7 : 7<p) (four : Target.FourCycle) (i j : Fin 4) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (residual i j) f g|≤
      ((p:ℝ)⁻¹*(16*(2*delta p+delta p^2)))*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let N (k : Fin 4) (v : Full p→ℝ) t := nrm (sliceLaw h3 k t) v
  let B t := kernelForm (sliceLaw h3 i t) (sliceLaw h3 j t) (difference i j t) f g
  let c := 16*(2*delta p+delta p^2)
  have hc : 0≤c := by dsimp [c,delta,densityFactor,Stars.r]; positivity
  have hcross : (fieldLaw p).expect (fun t => N i f t*N j g t)≤nrm (fullLaw p) f*nrm (fullLaw p) g := by
    change ip (fieldLaw p) (N i f) (N j g)≤_
    have h := (le_abs_self _).trans (abs_ip_le (fieldLaw p) (N i f) (N j g))
    rw [show nrm (fieldLaw p) (N i f)=_ from norm_disintegrate h3 i f,
      show nrm (fieldLaw p) (N j g)=_ from norm_disintegrate h3 j g] at h
    exact h
  have hB : |(fieldLaw p).expect B|≤c*(nrm (fullLaw p) f*nrm (fullLaw p) g) := by
    apply ((fieldLaw p).abs_expect_le B).trans
    apply le_trans ((fieldLaw p).expect_mono (g:=fun t => c*(N i f t*N j g t)) (fun t => ?_))
    · rw [FiniteLaw.expect_const_mul]; exact mul_le_mul_of_nonneg_left hcross hc
    · exact (slice h3 h7 four i j t f g).trans_eq (by dsimp [N,c]; ring)
  rw [residual_form h3,abs_mul,abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by dsimp [c]; ring)

noncomputable def totalResidual (x y : Full p) := ∑ e : Fin 4×Fin 4, residual e.1 e.2 x y
noncomputable def corePrice (p : ℕ) := 256*(p:ℝ)⁻¹*(2*delta p+delta p^2)

/-- The exact core-pin part of E_pin on independent halves, with
all 16 pins and their pairs of possibly different conditioned laws. -/
theorem total_price (h3 : p%4=3) (h7 : 7<p) (four : Target.FourCycle) (f : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) totalResidual f f|≤corePrice p*nrm (fullLaw p) f^2 := by
  unfold totalResidual
  rw [L20Cap.kernelForm_sum_kernel _ univ (fun e : Fin 4×Fin 4 => residual e.1 e.2)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun e _ => single_price h3 h7 four e.1 e.2 f f))
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  unfold corePrice; ring_nf; exact le_rfl

/-- Full core-pin replacement error after restricting to the physical
six-distinct induced half. -/
theorem induced_price (h3 : p%4=3) (h7 : 7<p) (four : Target.FourCycle) (h6 : 6≤Fintype.card (ZMod p)) (f : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) totalResidual f f|≤
      corePrice p/(L20Cap.prob (fullLaw p) Avoid)*nrm (halfLaw h6) f^2 := by
  let m := L20Cap.prob (fullLaw p) Avoid
  let g := fun x => (if Avoid x then (1:ℝ) else 0)*f x
  have hm : 0 < m := hP_pos h6
  have hn : nrm (fullLaw p) g^2=m*nrm (halfLaw h6) f^2 := nrm_condLaw _ _ hm f
  have hb := total_price h3 h7 four g
  rw [hn] at hb
  change |kernelForm (L20Cap.condLaw (fullLaw p) Avoid hm) (L20Cap.condLaw (fullLaw p) Avoid hm) totalResidual f f|≤_
  rw [L20Cap.kernelForm_condLaw,abs_mul]
  change |m⁻¹*m⁻¹| * |kernelForm (fullLaw p) (fullLaw p) totalResidual g g|≤_
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm.le) (inv_nonneg.mpr hm.le))]
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg (inv_nonneg.mpr hm.le) (inv_nonneg.mpr hm.le))).trans_eq
  change _=corePrice p/m*nrm (halfLaw h6) f^2
  field_simp

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
