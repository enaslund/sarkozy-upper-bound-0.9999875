module

public import Supplement.SelectedMiddleCoherentStarArms

/-! Exact crossed three-field factorization of the physical coherent
star/star trace. Both rectangle arms use their original normalizations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.PartV.CoherentDictionary
variable {p : ℕ} [Fact p.Prime]

noncomputable def crossKernel {X Y : Type*} (U : X→Triple (ZMod p)→ℝ) (V : Y→Triple (ZMod p)→ℝ) (x : X) (y : Y) :=
  (tripleLaw (fieldLaw p)).expect (fun q => U x q*V y (flip q))

theorem crossKernel_form {X Y : Type*} [Fintype X] [Fintype Y] (α : FiniteLaw X) (β : FiniteLaw Y)
    (U : X→Triple (ZMod p)→ℝ) (V : Y→Triple (ZMod p)→ℝ) (f : X→ℝ) (g : Y→ℝ) :
    kernelForm α β (crossKernel U V) f g=crossForm α β U V f g := by
  rw [kernelForm_apply]
  change ip α f (recOp β (fun x y => (tripleLaw (fieldLaw p)).expect (fun q => U x q*V y (flip q))) g)=_
  rw [recOp_featureComposition β (tripleLaw (fieldLaw p)) U (fun y q => V y (flip q)) g,←ip_recAdj]
  rfl

theorem crossKernel_physical (S : Support) (L L' : CoreT (ZMod p)→ZMod p→ℝ) (P P' : PairT (ZMod p)→ZMod p→ℝ)
    (x y : Full p) : crossKernel (arm true S L P') (arm false S L' P) x y=
      chamberTrace S x y*ip (fieldLaw p) (L x.1) (P y.2)*ip (fieldLaw p) (L' y.1) (P' x.2) := by
  let π := fieldLaw p
  let M := fun z => feature true S x z*feature false S y z
  let A := fun s => L x.1 s*P y.2 s
  let B := fun t => L' y.1 t*P' x.2 t
  have h (z s t : ZMod p) : arm true S L P' x (z,s,t)*arm false S L' P y (flip (z,s,t))=(M z*A s)*B t := by
    dsimp only [arm,triple,withArm,flip,M,A,B,feature,coreFeature,pairFeature]; ring
  have E : crossKernel (arm true S L P') (arm false S L' P) x y=(π.expect M*π.expect A)*π.expect B := by
    simp only [crossKernel,tripleLaw,FiniteLaw.expect_product,h,FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const,π]
  rw [E,chamberTrace_core]; rfl

theorem crossKernel_rotated (S : Support) (x y : Full p) :
    crossKernel (rotatedWE true S) (rotatedWE false S) x y=
      crossKernel (arm true S coreWKernel pairEKernel) (arm false S coreWKernel pairEKernel) x y := by
  simp only [crossKernel,rotatedWE_eq,tripleLaw,FiniteLaw.expect_product,flip]
  exact (fieldLaw p).expect_congr (fun z => expect_comm _ _ _)

noncomputable def zvPair (S : Support) := crossKernel (arm (p:=p) true S zCore pairVKernel) (arm false S zCore pairVKernel)
noncomputable def zeWv (S : Support) := crossKernel (arm (p:=p) true S zCore pairEKernel) (arm false S coreWKernel pairVKernel)
noncomputable def wvZe (S : Support) := crossKernel (arm (p:=p) true S coreWKernel pairVKernel) (arm false S zCore pairEKernel)
noncomputable def wePair (S : Support) := crossKernel (rotatedWE (p:=p) true S) (rotatedWE false S)

theorem starStar_trace (S : Support) (x y : Full p) : traceTerm (swap rectangleStar rectangleStar) S x y=
    rad p*(30*zvPair S x y+(2*Real.sqrt 30)*zeWv S x y+(2*Real.sqrt 30)*wvZe S x y+4*wePair S x y) := by
  simp only [zvPair,zeWv,wvZe,wePair,crossKernel_rotated,crossKernel_physical,traceTerm,swap]
  let A := ip (fieldLaw p) (zCore x.1) (pairVKernel y.2)
  let B := ip (fieldLaw p) (coreWKernel x.1) (pairEKernel y.2)
  let C := ip (fieldLaw p) (zCore y.1) (pairVKernel x.2)
  let D := ip (fieldLaw p) (coreWKernel y.1) (pairEKernel x.2)
  let H := chamberTrace S x y
  change Real.sqrt p*((((rad p*Real.sqrt 30)*A+(2*rad p)*B)*((rad p*Real.sqrt 30)*C+(2*rad p)*D))*H)=
    rad p*(30*(H*A*C)+(2*Real.sqrt 30)*(H*A*D)+(2*Real.sqrt 30)*(H*B*C)+4*(H*B*D))
  calc _ = (Real.sqrt p*rad p)*(rad p*((Real.sqrt 30)^2*(H*A*C)+(2*Real.sqrt 30)*(H*A*D)+(2*Real.sqrt 30)*(H*B*C)+4*(H*B*D))) := by ring
       _ = _ := by rw [rad_sqrt,one_mul,Real.sq_sqrt (by norm_num)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
