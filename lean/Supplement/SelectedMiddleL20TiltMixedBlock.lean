module

public import Supplement.SelectedMiddleL20TiltRectangleForms

/-! The mixed core/private compression has exactly its old coefficient times
the pair moment, for every score function. The centered linear and square
weights therefore contribute zero to this mixed block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.WeightedRectangle
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.PositiveRoots
open Protected.Features
open Protected.PrivatePin (fullLaw)

variable {p : ℕ} [Fact p.Prime]

noncomputable def coreKernel (W : ℝ→ℝ) (side : Bool) (x y : Full p) :=
  Ksoft x y * W (pairScore (CoreFibre.corePair side x.1).val (CoreFibre.corePair (!side) y.1).val)

noncomputable def privateKernel (W : ℝ→ℝ) (x y : Full p) := Ksoft x y*W (pairScore x.2.val y.2.val)

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

omit [Nonempty (CoreT (ZMod p))] in
theorem rec_one (C : CoreT (ZMod p)) : recOp pairLaw Rk (fun _ => 1) C=rmass C := by
  simp only [recOp,mul_one,rmass]

theorem adj_unit (h3 : p%4=3) (ha : aNorm p≠0) (b : PairT (ZMod p)) :
    recAdj coreLaw Rk (Schur.unitCore (p:=p)) b=aNorm p := by
  have H := adj_rmass (JointRows.PaleyGauss.chi_neg_one h3) b
  change coreLaw.expect (fun C => Rk C b*rmass C)=aNorm p^2 at H
  unfold recAdj Schur.unitCore
  simp only [div_eq_mul_inv,←mul_assoc,FiniteLaw.expect_mul_const,H]
  field_simp

theorem mixed_core (h3 : p%4=3) (ha : aNorm p≠0) (W : ℝ→ℝ) (side : Bool)
    (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (coreKernel W side) (coreLift f) (pairLift g)=
      (aNorm p*PairMeans.mean p W)*ip coreLaw f (recOp pairLaw Rk g) := by
  let K (C D : CoreT (ZMod p)) := W (pairScore (CoreFibre.corePair side C).val (CoreFibre.corePair (!side) D).val)
  have e : coreLift f=simple f (fun _ => 1) := by funext x; simp only [coreLift,simple,mul_one]
  rw [e]
  change kernelForm _ _ _ (simple f _) (simple Schur.unitCore g)=_
  refine (core_factor coreLaw pairLaw Rk K f Schur.unitCore (fun _ => 1) g).trans ?_
  have ef (C D : CoreT (ZMod p)) :
      (f C*Schur.unitCore D*K C D)*(recOp pairLaw Rk g C*recOp pairLaw Rk (fun _ => 1) D)=
      (f C*recOp pairLaw Rk g C/aNorm p)*(rmass D^2*K C D) := by rw [rec_one,Schur.unitCore]; ring
  have h (C : CoreT (ZMod p)) : coreLaw.expect (fun D => rmass D^2*K C D)=aNorm p^2*PairMeans.mean p W :=
    PairMeans.core h3 W (!side) (CoreFibre.corePair side C)
  simp only [ef,FiniteLaw.expect_const_mul,h]
  unfold ip
  rw [←FiniteLaw.expect_const_mul]
  apply coreLaw.expect_congr; intro C
  field_simp

theorem mixed_private (h3 : p%4=3) (ha : aNorm p≠0) (W : ℝ→ℝ)
    (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (privateKernel W) (coreLift f) (pairLift g)=
      (aNorm p*PairMeans.mean p W)*ip coreLaw f (recOp pairLaw Rk g) := by
  let K (b e : PairT (ZMod p)) := W (pairScore b.val e.val)
  have E : coreLift f=simple f (fun _ => 1) := by funext x; simp only [coreLift,simple,mul_one]
  rw [E]
  change kernelForm _ _ _ (simple f _) (simple Schur.unitCore g)=_
  refine (private_factor coreLaw pairLaw Rk K f Schur.unitCore (fun _ => 1) g).trans ?_
  rw [Cuts.expect_comm]
  have ef (e b : PairT (ZMod p)) :
      (1*g e*K b e)*(recAdj coreLaw Rk Schur.unitCore b*recAdj coreLaw Rk f e)=
      (aNorm p*(recAdj coreLaw Rk f e*g e))*K b e := by rw [adj_unit h3 ha]; ring
  simp only [ef,FiniteLaw.expect_const_mul,show ∀ e,pairLaw.expect (fun b => K b e)=PairMeans.mean p W
    from PairMeans.ordered_rev h3 W]
  rw [←ip_recAdj]
  unfold ip; rw [←FiniteLaw.expect_const_mul]
  apply pairLaw.expect_congr; intro b; ring

theorem mixed_score (h3 : p%4=3) (ha : aNorm p≠0) (W : ℝ→ℝ) (j : Fin 3)
    (f : CoreT (ZMod p)→ℝ) (g : PairT (ZMod p)→ℝ) :
    kernelForm (fullLaw p) (fullLaw p) (fun x y => Ksoft x y*W (score j x y)) (coreLift f) (pairLift g)=
      (aNorm p*PairMeans.mean p W)*ip coreLaw f (recOp pairLaw Rk g) := by
  fin_cases j
  · exact mixed_core h3 ha W false f g
  · exact mixed_private h3 ha W f g
  · exact mixed_core h3 ha W true f g

theorem point_mass (hp : 1024≤p) (h3 : p%4=3) (w : Target.Weil) : aNorm p ≠ 0 :=
  ((aMinus_pos hp).trans_le (aNorm_lower h3 hp w)).ne'

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.WeightedRectangle
