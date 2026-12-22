module

public import Supplement.SelectedMiddleL20TiltCubicPairBlock
public import Supplement.SelectedMiddleL20TiltCubicPairAnalysis

/-! The three sparse Fourier entries are the centered transforms of the two actual
core pairs and the actual private pair. The same `1/√p` scale is used in each arm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.PositiveRoots Sarkozy.Cuts
open Sarkozy.Recentering
open Sarkozy.SpectralC (rp starMean starKer chiRe)
open Sarkozy.SpectralC.TwoLabel (fieldLaw)
open PairTransform (kernel centeredArm arm)
variable {p : ℕ} [Fact p.Prime]

private theorem feature_mean (T : Finset (Fin 6)) (x : Fin 6→ZMod p) :
    starMean T x=(fieldLaw p).expect (fun s=>StarMatrix.psi T s x) := by
  simp only [starMean,starKer,fieldLaw,FiniteLaw.expect_uniform,ZMod.card,StarMatrix.psi,←mul_sum,div_eq_mul_inv,mul_comm]

private theorem centered_adj {X : Type*} [Fintype X] (μ : FiniteLaw X) (k : X→ZMod p→ℝ) (f : X→ℝ) (z : ZMod p) :
    μ.expect (fun c=>(rp p)⁻¹*(k c z-(fieldLaw p).expect (k c))*f c) =
      (rp p)⁻¹*center (fieldLaw p) (recAdj μ k f) z := by
  unfold center recAdj
  rw [Cuts.expect_comm]
  simp only [FiniteLaw.expect_mul_const]
  rw [←FiniteLaw.expect_sub,←FiniteLaw.expect_const_mul]
  exact μ.expect_congr (fun c=>by ring)

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def privateArm (v : PairT (ZMod p)→ℝ) := center (fieldLaw p) (recAdj pairLaw kernel v)

theorem physical_arms (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) (hn : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (t : ZMod p) :
    joint hn u v ac t=(((rp p)⁻¹*centeredArm false (fun _=>1) u t:ℝ):ℂ) ∧
    joint hn u v ca t=(((rp p)⁻¹*centeredArm true (fun _=>1) u t:ℝ):ℂ) ∧
    joint hn u v bb t=(((rp p)⁻¹*privateArm v t:ℝ):ℂ) := by
  let b : PairT (ZMod p) := Classical.ofNonempty
  let c : CoreT (ZMod p) := Classical.ofNonempty
  have acf (C : CoreT (ZMod p)) (z : ZMod p) : StarMatrix.psi {0,1} z (labels (C,b))=kernel (CoreFibre.corePair false C) z := by
    simp [StarMatrix.psi,kernel,psiP,chiRe,chi,labels,emb,CoreFibre.corePair,aPr]
  have caf (C : CoreT (ZMod p)) (z : ZMod p) : StarMatrix.psi {4,5} z (labels (C,b))=kernel (CoreFibre.corePair true C) z := by
    simp [StarMatrix.psi,kernel,psiP,chiRe,chi,labels,emb,CoreFibre.corePair,cPr]
  have bbf (B : PairT (ZMod p)) (z : ZMod p) : StarMatrix.psi {2,3} z (labels (c,B))=kernel B z := by
    simp [StarMatrix.psi,kernel,psiP,chiRe,chi,labels,emb]
  constructor
  · unfold joint ac
    simp only [Sum.elim_inl,core_coordinate h6,coreFeatureValue,physicalFeature]
    change (coreLaw.expect (fun C=>(rp p)⁻¹*(StarMatrix.psi {0,1} t (labels (C,b))-starMean {0,1} (labels (C,b)))*u C):ℂ)=_
    simp only [feature_mean,acf,centeredArm,arm,one_mul]
    exact congrArg Complex.ofReal (centered_adj coreLaw _ u t)
  constructor
  · unfold joint ca
    simp only [Sum.elim_inl,core_coordinate h6,coreFeatureValue,physicalFeature]
    change (coreLaw.expect (fun C=>(rp p)⁻¹*(StarMatrix.psi {4,5} t (labels (C,b))-starMean {4,5} (labels (C,b)))*u C):ℂ)=_
    simp only [feature_mean,caf,centeredArm,arm,one_mul]
    exact congrArg Complex.ofReal (centered_adj coreLaw _ u t)
  · unfold joint bb
    simp only [Sum.elim_inr,pair_coordinate h3 h6,pairFeatureValue,physicalFeature]
    change (pairLaw.expect (fun B=>(rp p)⁻¹*(StarMatrix.psi {2,3} t (labels (c,B))-starMean {2,3} (labels (c,B)))*v B):ℂ)=_
    simp only [feature_mean,bbf,privateArm]
    exact congrArg Complex.ofReal (centered_adj pairLaw _ v t)

omit [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] in
private theorem ip_real (f g : ZMod p→ℝ) :
    Sarkozy.SpectralC.ip (fun t => (f t:ℂ)) (fun t => (g t:ℂ)) = (ip (fieldLaw p) f g:ℂ) := by
  simp [Sarkozy.SpectralC.ip,Recentering.ip,fieldLaw,FiniteLaw.expect_uniform,ZMod.card,div_eq_mul_inv,mul_comm]


theorem module_coordinates (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) (hn : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    let T := fun s => centeredArm s (fun _=>1) u
    let V := privateArm v
    moduleForm hn 1 u v-moduleForm hn 0 u v=
      (rp p)⁻¹*(ip (fieldLaw p) (T false) (T true)+ip (fieldLaw p) (T true) (T false)+ip (fieldLaw p) V V)/3 := by
  dsimp only
  let T := fun s=>centeredArm s (fun _=>1) u
  let V := privateArm v
  have arms := physical_arms h3 h6 hn u v
  have a : joint hn u v ac = fun t => (((rp p)⁻¹*T false t:ℝ):ℂ) := funext (fun t=>(arms t).1)
  have b : joint hn u v ca = fun t => (((rp p)⁻¹*T true t:ℝ):ℂ) := funext (fun t=>(arms t).2.1)
  have d : joint hn u v bb = fun t => (((rp p)⁻¹*V t:ℝ):ℂ) := funext (fun t=>(arms t).2.2)
  have sc (f g : ZMod p→ℝ) : ip (fieldLaw p) (fun t=>(rp p)⁻¹*f t) (fun t=>(rp p)⁻¹*g t)=
      (rp p)⁻¹^2*ip (fieldLaw p) f g := by
    unfold ip; rw [←FiniteLaw.expect_const_mul]; apply FiniteLaw.expect_congr; intro t; ring
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have rr : rp p≠0 := by unfold rp; positivity
  rw [module_pair]
  unfold pairPart
  rw [a,b,d,ip_real,ip_real,ip_real,sc,sc,sc]
  simp only [←Complex.ofReal_add,show (3:ℂ)=((3:ℝ):ℂ) from by norm_num,←Complex.ofReal_div,
    Complex.ofReal_re]
  field_simp
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
