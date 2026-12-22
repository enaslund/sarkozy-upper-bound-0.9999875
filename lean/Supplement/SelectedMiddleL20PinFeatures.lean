module

public import Supplement.SelectedMiddleL20ConstantPins

/-! Factor the constant incidences through the auxiliary field. The
field measure is normalized, so the common prefactor is exactly 1/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open PrivatePin (Full fullLaw)

variable {X : Type*} [Fintype X] {p : ℕ} [Fact p.Prime]

/-- Normalized kernel for h ↦ w(x) h(L(x)). -/
noncomputable def feature (L : X→ZMod p) (w : X→ℝ) (x : X) (z : ZMod p) :=
  if L x=z then (p:ℝ)*w x else 0

omit [Fintype X] in
theorem action (L : X→ZMod p) (w : X→ℝ) (h : ZMod p→ℝ) (x : X) :
    recOp (fieldLaw p) (feature L w) h x=w x*h (L x) := by
  unfold recOp feature fieldLaw
  have eq (z : ZMod p) : (if L x=z then (p:ℝ)*w x else 0)*h z=if L x=z then (p:ℝ)*w x*h z else 0 := by split_ifs <;> simp
  rw [FiniteLaw.expect_congr _ eq,uniform_diagonal_expect (L x) (fun z => (p:ℝ)*w x*h z),ZMod.card]
  have hp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  field_simp

theorem form (ν : FiniteLaw X) (I J : X→ZMod p) (w v f g : X→ℝ) :
    kernelForm ν ν (fun x y => if I x=J y then w x*v y else 0) f g =
      (p:ℝ)⁻¹*ip (fieldLaw p) (recAdj ν (feature I w) f) (recAdj ν (feature J v) g) := by
  rw [ip_recAdj,kernelForm_apply]
  unfold ip
  rw [←FiniteLaw.expect_const_mul]
  apply FiniteLaw.expect_congr; intro x
  rw [action]
  have hp : (p:ℝ)≠0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  have he (y : X) : (if I x=J y then w x*v y else 0)*g y=
      ((p:ℝ)⁻¹*w x)*(feature J v y (I x)*g y) := by
    by_cases h : I x=J y
    · simp only [h,feature,↓reduceIte]; field_simp
    · simp [h,Ne.symm h,feature]
  rw [FiniteLaw.expect_congr _ he,FiniteLaw.expect_const_mul]
  unfold recAdj; ring

theorem form_bound (ν : FiniteLaw X) (I J : X→ZMod p) (w v : X→ℝ) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hA : ∀ h,nrm ν (fun x => w x*h (I x))≤a*nrm (fieldLaw p) h)
    (hB : ∀ h,nrm ν (fun x => v x*h (J x))≤b*nrm (fieldLaw p) h) (f g : X→ℝ) :
    |kernelForm ν ν (fun x y => if I x=J y then w x*v y else 0) f g|≤
      ((p:ℝ)⁻¹*(a*b))*nrm ν f*nrm ν g := by
  have hI := nrm_recAdj_le ν (fieldLaw p) (feature I w) ha (fun h => by simpa only [funext (action I w h)] using hA h) f
  have hJ := nrm_recAdj_le ν (fieldLaw p) (feature J v) hb (fun h => by simpa only [funext (action J v h)] using hB h) g
  rw [form,abs_mul,abs_of_nonneg (by positivity : 0≤(p:ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left ((abs_ip_le _ _ _).trans (mul_le_mul hI hJ (nrm_nonneg _ _) (mul_nonneg ha (nrm_nonneg _ _)))) (by positivity)).trans_eq
  ring

noncomputable def F (i j : Fin 4) (x : Full p) (z : ZMod p) :=
  feature (fun y : Full p => y.1.val i) (fun y => CorePin.incident j (y.1.val i) y.2) x z

noncomputable def G (l : Fin 2) (x : Full p) (z : ZMod p) :=
  feature (fun y : Full p => Completions.ends y.2 l) (fun y => Kz (Completions.ends y.2 l) y.1.val) x z

/-- The sixteen constant core pins factor through the paper's
F_i^{σ_j}(F_j^{σ_i})*, in the full auxiliary label space. -/
theorem core_form (ν : FiniteLaw (Full p)) (i j : Fin 4) (f g : Full p→ℝ) :
    kernelForm ν ν (coreConstant (i,j)) f g=(p:ℝ)⁻¹*ip (fieldLaw p) (recAdj ν (F i j) f) (recAdj ν (F j i) g) := by
  have he (x y : Full p) : coreConstant (i,j) x y=if x.1.val i=y.1.val j then
      CorePin.incident j (x.1.val i) x.2*CorePin.incident i (y.1.val j) y.2 else 0 := by
    by_cases h : x.1.val i=y.1.val j <;> simp [coreConstant,h]
  rw [funext (fun x => funext (he x))]
  exact form ν (fun x => x.1.val i) (fun y => y.1.val j) _ _ f g

/-- The four constant private pins are q G_l G_{l'}* on the same label space. -/
theorem private_form (ν : FiniteLaw (Full p)) (l m : Fin 2) (f g : Full p→ℝ) :
    kernelForm ν ν (privateConstant (l,m)) f g=(p:ℝ)⁻¹*ip (fieldLaw p) (recAdj ν (G l) f) (recAdj ν (G m) g) := by
  have he (x y : Full p) : privateConstant (l,m) x y=if Completions.ends x.2 l=Completions.ends y.2 m then
      Kz (Completions.ends x.2 l) x.1.val*Kz (Completions.ends y.2 m) y.1.val else 0 := by
    by_cases h : Completions.ends x.2 l=Completions.ends y.2 m <;> simp [privateConstant,h]
  rw [funext (fun x => funext (he x))]
  exact form ν (fun x => Completions.ends x.2 l) (fun y => Completions.ends y.2 m) _ _ f g

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
