module

public import Supplement.SelectedMiddleL20CompressedFeatures

/-! Factor B through the uniform auxiliary field before taking either of its protected blocks. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open PrivatePin (Full)

variable {p : ℕ} [Fact p.Prime]

private theorem point_form {X : Type*} (I J : X→ZMod p) (w v : X→ℝ) (x y : X) :
    (if I x=J y then w x*v y else 0) =
      (p:ℝ)⁻¹*(fieldLaw p).expect (fun z => feature I w x z*feature J v y z) := by
  rw [show (fieldLaw p).expect (fun z => feature I w x z*feature J v y z)=w x*feature J v y (I x) from action _ _ _ x]
  have hn : (p:ℝ)≠0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  by_cases h : I x=J y
  · simp only [h,feature,↓reduceIte]; field_simp
  · simp [h,Ne.symm h,feature]

theorem B_gram (x y : Full p) : B x y=(p:ℝ)⁻¹*(fieldLaw p).expect (fun z =>
    (∑ e : Fin 4×Fin 4,F e.1 e.2 x z*F e.2 e.1 y z)+
    (∑ e : Fin 2×Fin 2,G e.1 x z*G e.2 y z)) := by
  have ec (e : Fin 4×Fin 4) : coreConstant e x y=(p:ℝ)⁻¹*(fieldLaw p).expect (fun z => F e.1 e.2 x z*F e.2 e.1 y z) := by
    unfold F; rw [←point_form]; by_cases h : x.1.val e.1=y.1.val e.2 <;> simp [coreConstant,h]
  have eb (e : Fin 2×Fin 2) : privateConstant e x y=(p:ℝ)⁻¹*(fieldLaw p).expect (fun z => G e.1 x z*G e.2 y z) := by
    unfold G; rw [←point_form]; by_cases h : Completions.ends x.2 e.1=Completions.ends y.2 e.2 <;> simp [privateConstant,h]
  simp only [B,ec,eb,FiniteLaw.expect_add,Sarkozy.Peyre.expect_sum,mul_add,mul_sum]

section Linear
variable {X I : Type*} (P : (X→ℝ)→ₗ[ℝ]ℝ)

theorem lin_scale (c : ℝ) (f : X→ℝ) : P (fun x => c*f x)=c*P f := P.map_smul c f

theorem lin_right_scale (c : ℝ) (f : X→ℝ) : P (fun x => f x*c)=P f*c := by
  simp_rw [mul_comm _ c]; exact lin_scale P c f

theorem lin_add (f g : X→ℝ) : P (fun x => f x+g x)=P f+P g := P.map_add _ _

theorem lin_sum [Fintype I] (f : I→X→ℝ) : P (fun x => ∑ i,f i x)=∑ i,P (f i) := by
  rw [←map_sum]; congr 1; funext x; simp only [Finset.sum_apply]

theorem lin_expect [Fintype I] (μ : FiniteLaw I) (f : I→X→ℝ) :
    P (fun x => μ.expect (fun i => f i x))=μ.expect (fun i => P (f i)) := by
  unfold FiniteLaw.expect
  rw [lin_sum]; simp only [lin_scale]

end Linear

theorem B_block (P Q : (Full p→ℝ)→ₗ[ℝ]ℝ) :
    P (fun x => Q (B x))=(p:ℝ)⁻¹*(fieldLaw p).expect (fun z =>
      (∑ e : Fin 4×Fin 4,P (fun x => F e.1 e.2 x z)*Q (fun y => F e.2 e.1 y z))+
      (∑ e : Fin 2×Fin 2,P (fun x => G e.1 x z)*Q (fun y => G e.2 y z))) := by
  have e (x : Full p) : Q (B x)=(p:ℝ)⁻¹*(fieldLaw p).expect (fun z =>
      (∑ e : Fin 4×Fin 4,F e.1 e.2 x z*Q (fun y => F e.2 e.1 y z))+
      (∑ e : Fin 2×Fin 2,G e.1 x z*Q (fun y => G e.2 y z))) := by
    rw [funext (B_gram x)]
    simp only [lin_scale,lin_expect,lin_add,lin_sum]
  simp only [e,lin_scale,lin_expect,lin_add,lin_sum,lin_right_scale]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
