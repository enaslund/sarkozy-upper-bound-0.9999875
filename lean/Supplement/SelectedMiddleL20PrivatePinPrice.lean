module

public import Supplement.SelectedMiddleL20PrivatePinLaw
public import Supplement.SelectedMiddleL20PinSwap

/-! Integrate the verified private-pin repair over the shared label. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.PrivatePin
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC.TwoLabel

variable {p : ℕ} [Fact p.Prime]
abbrev Full (p : ℕ) [Fact p.Prime] := CoreT (ZMod p)×PairT (ZMod p)

/-- The error from replacing one full private pin by its constant kernel. -/
noncomputable def residual (i j : Fin 2) (x y : Full p) :=
  let t := Completions.ends x.2 i
  if t=Completions.ends y.2 j then Ksoft x y-Kz t x.1.val*Kz t y.1.val else 0

variable [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))]

theorem residual_form (i j : Fin 2) (f g : Full p→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (residual i j) f g=(p:ℝ)⁻¹*(fieldLaw p).expect
      (fun t => kernelForm (sliceLaw t) (sliceLaw t) (difference t)
        (f ∘ unpack i t) (g ∘ unpack j t)) := by
  rw [kernelForm_apply,disintegrate i,←FiniteLaw.expect_const_mul]
  apply FiniteLaw.expect_congr; intro t
  rw [kernelForm_apply,←FiniteLaw.expect_const_mul]
  apply slice_congr; intro x hx
  have hi := pack_ends i hx
  rw [disintegrate j]
  let inner := (sliceLaw t).expect (fun y => difference t x y*g (unpack j t y))
  have hinner (w : ZMod p) : (sliceLaw w).expect
      (fun y => residual i j (unpack i t x) (unpack j w y)*g (unpack j w y))=if t=w then inner else 0 := by
    by_cases hw : t=w
    · subst w; rw [ite_eq_left rfl]
      apply slice_congr; intro y hy
      have hj := pack_ends j hy
      have hl : Completions.ends (unpack i t x).2 i=t := hi.1
      have hr : Completions.ends (unpack j t y).2 j=t := hj.1
      rw [residual,hl,hr,ite_eq_left rfl,at_pin _ _ i j t hl hr]
      change difference t (x.1,Completions.ends (pack i t x.2) (1-i)) (y.1,Completions.ends (pack j t y.2) (1-j))*_=_
      rw [hi.2,hj.2]
    · rw [ite_eq_right hw,←FiniteLaw.expect_const (sliceLaw w) 0]
      apply slice_congr; intro y hy
      have hl : Completions.ends (unpack i t x).2 i=t := hi.1
      have hr : Completions.ends (unpack j w y).2 j=w := (pack_ends j hy).1
      rw [residual,hl,hr,ite_eq_right hw,zero_mul]
  rw [FiniteLaw.expect_congr _ hinner]
  change f (unpack i t x)*(FiniteLaw.uniform (ZMod p)).expect (fun w => if t=w then inner else 0)=_
  rw [uniform_diagonal_const,ZMod.card]
  dsimp only [Function.comp_apply,inner]; ring

theorem norm_disintegrate (i : Fin 2) (f : Full p→ℝ) :
    nrm (fieldLaw p) (fun t => nrm (sliceLaw t) (f ∘ unpack i t))=nrm (fullLaw p) f := by
  apply (sq_eq_sq₀ (nrm_nonneg _ _) (nrm_nonneg _ _)).mp
  rw [nrm_sq_expect,nrm_sq_expect,disintegrate i]
  exact FiniteLaw.expect_congr _ (fun t => nrm_sq_expect _ _)

/-- A single private pin is paid for at 256 q(2δ_b+δ_b²) on the original
independent half law, uniformly over the two chosen slots. -/
theorem single_price (h3 : p%4=3) (h7 : 7<p) (i j : Fin 2) (f g : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) (residual i j) f g|≤
      ((p:ℝ)⁻¹*(256*(2*delta p+delta p^2)))*nrm (fullLaw p) f*nrm (fullLaw p) g := by
  let N (i : Fin 2) (v : Full p→ℝ) t := nrm (sliceLaw t) (v ∘ unpack i t)
  let B t := kernelForm (sliceLaw t) (sliceLaw t) (difference t) (f ∘ unpack i t) (g ∘ unpack j t)
  let c := 256*(2*delta p+delta p^2)
  have hc : 0≤c := by have := Real.sqrt_nonneg (coreCubeDensity p*(15/(p:ℝ))/(1-(p:ℝ)⁻¹)); dsimp [c,delta]; positivity
  have hcross : (fieldLaw p).expect (fun t => N i f t*N j g t)≤nrm (fullLaw p) f*nrm (fullLaw p) g := by
    change ip (fieldLaw p) (N i f) (N j g)≤_
    have h := (le_abs_self _).trans (abs_ip_le (fieldLaw p) (N i f) (N j g))
    rw [show nrm (fieldLaw p) (N i f)=_ from norm_disintegrate i f,
      show nrm (fieldLaw p) (N j g)=_ from norm_disintegrate j g] at h
    exact h
  have hB : |(fieldLaw p).expect B|≤c*(nrm (fullLaw p) f*nrm (fullLaw p) g) := by
    apply ((fieldLaw p).abs_expect_le B).trans
    apply le_trans ((fieldLaw p).expect_mono (g:=fun t => c*(N i f t*N j g t)) (fun t => ?_))
    · rw [FiniteLaw.expect_const_mul]
      exact mul_le_mul_of_nonneg_left hcross hc
    · exact (slice h3 h7 t (f ∘ unpack i t) (g ∘ unpack j t)).trans_eq (by dsimp [N,c,sliceLaw]; ring)
  rw [residual_form,abs_mul,abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by dsimp [c]; ring)

/-- Sum of the four errors incurred by replacing the full private pins by
their corresponding constant pin-incidence kernels. -/
noncomputable def totalResidual (x y : Full p) := ∑ e : Fin 2×Fin 2, residual e.1 e.2 x y

noncomputable def privatePrice (p : ℕ) := 1024*(p:ℝ)⁻¹*(2*delta p+delta p^2)

/-- The private-pin part of E_pin on independent halves. -/
theorem total_price (h3 : p%4=3) (h7 : 7<p) (f : Full p→ℝ) :
    |kernelForm (fullLaw p) (fullLaw p) totalResidual f f|≤privatePrice p*nrm (fullLaw p) f^2 := by
  unfold totalResidual
  rw [L20Cap.kernelForm_sum_kernel _ univ (fun e : Fin 2×Fin 2 => residual e.1 e.2)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun e _ => single_price h3 h7 e.1 e.2 f f))
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  unfold privatePrice; ring_nf; exact le_rfl

/-- The private-pin part on the physical induced six-distinct half. -/
theorem induced_price (h3 : p%4=3) (h7 : 7<p) (h6 : 6≤Fintype.card (ZMod p)) (f : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) totalResidual f f|≤
      privatePrice p/(L20Cap.prob (fullLaw p) Avoid)*nrm (halfLaw h6) f^2 := by
  let m := L20Cap.prob (fullLaw p) Avoid
  let g := fun x => (if Avoid x then (1:ℝ) else 0)*f x
  have hm : 0 < m := hP_pos h6
  have hn : nrm (fullLaw p) g^2=m*nrm (halfLaw h6) f^2 := nrm_condLaw _ _ hm f
  have hb := total_price h3 h7 g
  rw [hn] at hb
  change |kernelForm (L20Cap.condLaw (fullLaw p) Avoid hm) (L20Cap.condLaw (fullLaw p) Avoid hm) totalResidual f f|≤_
  rw [L20Cap.kernelForm_condLaw,abs_mul]
  change |m⁻¹*m⁻¹| * |kernelForm (fullLaw p) (fullLaw p) totalResidual g g|≤_
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm.le) (inv_nonneg.mpr hm.le))]
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg (inv_nonneg.mpr hm.le) (inv_nonneg.mpr hm.le))).trans_eq
  change _=privatePrice p/m*nrm (halfLaw h6) f^2
  field_simp

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.PrivatePin
