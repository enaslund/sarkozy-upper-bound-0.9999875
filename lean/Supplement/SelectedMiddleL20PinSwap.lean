module

public import Supplement.SelectedMiddleL20PrivatePin
public import Supplement.SelectedMiddleL20Completions
public import Sarkozy.PositiveRoots.SquareL20
public import Sarkozy.Cuts.NormSums

/-! Swapped-product perturbation and the private-pin slice in Section 20b. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering

section Swap
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- On the product half law, subtracting the constant from a swapped
rectangle whose one-rectangle error is δ costs 2δ+δ². -/
theorem swapped_error (α : FiniteLaw X) (β : FiniteLaw Y) (K : X→Y→ℝ) {δ : ℝ}
    (hδ : 0≤δ) (hK : ∀ f, nrm α (recOp β K f)≤δ*nrm β f) (f g : X×Y→ℝ) :
    |kernelForm (α.product β) (α.product β) (fun x y => (1+K x.1 y.2)*(1+K y.1 x.2)-1) f g|≤
      (2*δ+δ^2)*nrm (α.product β) f*nrm (α.product β) g := by
  let ν := α.product β
  let U := fun (x y : X×Y) => K x.1 y.2
  let V := fun (x y : X×Y) => K y.1 x.2
  let W := fun (x y : X×Y) => K x.1 y.2*K y.1 x.2
  let marg := fun (g : X×Y→ℝ) y => α.expect (fun x => g (x,y))
  have hm (g : X×Y→ℝ) : nrm β (marg g)≤nrm ν g := by
    apply le_of_sq_le_sq _ (nrm_nonneg _ _)
    rw [nrm_sq_expect,nrm_sq_expect,FiniteLaw.expect_product,expect_comm]
    exact β.expect_mono (fun y => α.mean_sq_le_second_moment (fun x => g (x,y)))
  have hU (f g : X×Y→ℝ) : |kernelForm ν ν U f g|≤δ*nrm ν f*nrm ν g := by
    have act (x : X×Y) : ν.expect (fun y => U x y *g y)=recOp β K (marg g) x.1 := by
      dsimp only [ν]
      rw [FiniteLaw.expect_product,expect_comm]
      apply β.expect_congr; intro y
      exact α.expect_const_mul (K x.1 y) (fun x' => g (x',y))
    have hn : nrm ν (fun x => recOp β K (marg g) x.1)=nrm α (recOp β K (marg g)) := by
      unfold nrm ip
      rw [FiniteLaw.expect_product]; simp only [FiniteLaw.expect_const]
    rw [kernelForm_apply]
    simp_rw [act]
    change |ip ν f (fun x => recOp β K (marg g) x.1)|≤_
    apply (abs_ip_le _ _ _).trans
    rw [hn]
    exact (mul_le_mul_of_nonneg_left ((hK _).trans (mul_le_mul_of_nonneg_left (hm g) hδ)) (nrm_nonneg _ _)).trans_eq (by ring)
  have hV := hU g f
  have htrans : kernelForm ν ν V f g=kernelForm ν ν U g f := kernelForm_transpose ν ν U g f
  rw [←htrans] at hV
  have hW : |kernelForm ν ν W f g|≤δ^2*nrm ν f*nrm ν g := by
    rw [kernelForm_apply]
    change |ip ν f (swapOp α β K g)|≤_
    exact (abs_ip_le _ _ _).trans ((mul_le_mul_of_nonneg_left (nrm_swapOp_le α β K hδ hK g) (nrm_nonneg _ _)).trans_eq (by ring))
  have hx (x y : X×Y) : (1+K x.1 y.2)*(1+K y.1 x.2)-1=1*U x y+1*V x y+1*W x y := by dsimp [U,V,W]; ring
  simp_rw [hx]
  rw [PositiveRoots.kernelForm_add3]
  simp only [one_mul]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hU f g) hV)) hW)
  dsimp only [ν]; ring_nf; exact le_rfl

end Swap

namespace PrivatePin
open SpectralC.TwoLabel

variable {p : ℕ} [Fact p.Prime]

/-- The 4×1 conditional rectangle operator price; its square is exactly
the expression in Section 20b, equation (I.16). -/
noncomputable def delta (p : ℕ) := Real.sqrt (coreCubeDensity p*(15/(p:ℝ))/(1-(p:ℝ)⁻¹))

abbrev Slice (p : ℕ) [Fact p.Prime] := CoreT (ZMod p)×ZMod p

/-- The full minus constant private-pin kernel in the chart (core, free
private label) after fixing the shared private label t. -/
noncomputable def difference (t : ZMod p) (x y : Slice p) :=
  (Kz t x.1.val*Kz t y.1.val)*(Kz y.2 x.1.val*Kz x.2 y.1.val-1)

/-- Pointwise identification for each of the four actual choices of pinned
coordinates in the old swapped rectangle. -/
theorem at_pin (x y : CoreT (ZMod p)×PairT (ZMod p)) (i j : Fin 2) (t : ZMod p)
    (hx : Completions.ends x.2 i=t) (hy : Completions.ends y.2 j=t) :
    Ksoft x y-Kz t x.1.val*Kz t y.1.val=
      difference t (x.1,Completions.ends x.2 (1-i)) (y.1,Completions.ends y.2 (1-j)) := by
  fin_cases i <;> fin_cases j <;> dsimp [Completions.ends] at hx hy ⊢ <;>
    simp only [Ksoft,Rk,difference] <;> rw [hx,hy] <;> ring

/-- The full 256(2δ_b+δ_b²) residual on any fixed private-pin slice,
including the two incident factors at the shared label. -/
theorem slice [Nonempty (CoreT (ZMod p))] (h3 : p%4=3) (h7 : 7<p)
    (t : ZMod p) (f g : Slice p→ℝ) :
    let ν := (coreLaw (F:=ZMod p)).product (other t)
    |kernelForm ν ν (difference t) f g|≤
      256*(2*delta p+delta p^2)*nrm ν f*nrm ν g := by
  let ν := (coreLaw (F:=ZMod p)).product (other t)
  let b := fun x : Slice p => Kz t x.1.val
  let k := fun (C : CoreT (ZMod p)) (s : ZMod p) => kernel C.val s
  let E := fun x y : Slice p => (1+k x.1 y.2)*(1+k y.1 x.2)-1
  have eq : kernelForm ν ν (difference t) f g=kernelForm ν ν E (fun x => b x*f x) (fun y => b y*g y) := by
    simp only [kernelForm,LinearMap.mk₂_apply]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    dsimp [difference,b,k,E,kernel]; ring
  have hb (x : Slice p) : |b x|≤16 := by
    rw [abs_of_nonneg (Kz_nonneg (JointRows.PaleyGauss.chi_neg_one h3) x.1.property t)]
    exact Kz_le (JointRows.PaleyGauss.chi_neg_one h3) x.1.property t
  have hd : 0≤delta p := Real.sqrt_nonneg _
  have hs : (delta p)^2=coreCubeDensity p*(15/(p:ℝ))/(1-(p:ℝ)⁻¹) := by
    have h := other_pos t
    rw [other_mass] at h
    exact Real.sq_sqrt (div_nonneg (mul_nonneg (coreCubeDensity_pos h7).le (by positivity)) h.le)
  have hδ (u : ZMod p→ℝ) : nrm coreLaw (recOp (other t) k u)≤delta p*nrm (other t) u := by
    apply nrm_le_of_sq_le _ _ hd
    rw [hs]; exact physical h3 h7 t u
  have H := swapped_error coreLaw (other t) k hd hδ (fun x => b x*f x) (fun y => b y*g y)
  have hp : 0≤2*delta p+delta p^2 := by positivity
  change |kernelForm ν ν (difference t) f g|≤_
  rw [eq]
  apply H.trans
  calc
    _ ≤ ((2*delta p+delta p^2)*(16*nrm ν f))*(16*nrm ν g) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (nrm_mul_le ν b f (by norm_num) hb) hp)
        (nrm_mul_le ν b g (by norm_num) hb) (nrm_nonneg _ _) (mul_nonneg hp (mul_nonneg (by norm_num) (nrm_nonneg _ _)))
    _ = _ := by dsimp only [ν]; ring

end PrivatePin
end Sarkozy.RecordInduction.MiddleRoot.L20.Protected
