module

public import Supplement.SelectedMiddleL20PinProjections

/-! Pointwise kernel form of the protected feature projections, including their constant columns. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open PrivatePin (Full)

variable {p : ℕ} [Fact p.Prime]

/-- Kernel of the identity for the uniform law on the auxiliary field. -/
noncomputable def point (a z : ZMod p) := if a=z then (p:ℝ) else 0

omit [Fact p.Prime] in
theorem point_symm (a z : ZMod p) : point a z=point z a := by by_cases h : a=z <;> simp [point,h,Ne.symm]

theorem point_test (f : ZMod p→ℝ) (z : ZMod p) :
    (fieldLaw p).expect (fun s => f s*point s z)=f z := by
  have h (s : ZMod p) : f s*point s z=feature id (fun _ => 1) z s*f s := by
    rw [point_symm]; unfold point feature; simp only [id_eq]; split_ifs <;> ring
  rw [FiniteLaw.expect_congr _ h]
  simpa only [recOp,id_eq,one_mul] using action id (fun _ : ZMod p => 1) f z

theorem test_feature (K : Full p→ZMod p→ℝ) (z : ZMod p) :
    recOp (fieldLaw p) K (fun s => point s z)=(fun x => K x z) := by
  funext x; exact point_test (K x) z

theorem point_mean (z : ZMod p) : (fieldLaw p).expect (fun s => point s z)=1 := by
  simpa only [one_mul] using point_test (fun _ : ZMod p => 1) z

variable [Nonempty (PairT (ZMod p))]

theorem core_F_kernel (h3 : p%4=3) (i j : Fin 4) (C : CoreT (ZMod p)) (z : ZMod p) :
    corePart (fun x => F i j x z) C=(1-(p:ℝ)⁻¹)*point (C.val i) z := by
  rw [←test_feature]; exact core_F h3 i j _ C

theorem core_G_kernel (l : Fin 2) (C : CoreT (ZMod p)) (z : ZMod p) :
    corePart (fun x => G l x z) C=Kz z C.val := by
  rw [←test_feature]
  change pairLaw.expect (fun b => recOp (fieldLaw p) (feature _ _) _ (C,b))=_
  simp only [action,pair_coord l (fun s => Kz s C.val*point s z),point_test]

variable [Nonempty (CoreT (ZMod p))]

theorem private_F_kernel (h3 : p%4=3) (i j : Fin 4) (b : PairT (ZMod p)) (z : ZMod p) :
    privatePart (fun x => F i j x z) b=k p*(CorePin.incident j z b-(1-(p:ℝ)⁻¹)) := by
  have ew : Wop (fun s => point s z) b=chi (b.val.1-z)*chi (b.val.2-z) := by
    convert point_test (fun s => chi (b.val.1-s)*chi (b.val.2-s)) z using 1
    rw [Wop,fieldLaw,FiniteLaw.expect_uniform,div_eq_inv_mul]
  rw [←test_feature,private_F h3,point_mean,ew,incident_expand]
  simp only [R,point_test]; ring

theorem private_G_kernel (l : Fin 2) (b : PairT (ZMod p)) (z : ZMod p) :
    privatePart (fun x => G l x z) b=kPrime p*(point (Completions.ends b l) z-1) := by
  rw [←test_feature,private_G,point_mean]

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features
