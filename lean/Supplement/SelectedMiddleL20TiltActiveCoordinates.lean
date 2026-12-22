module

public import Supplement.SelectedMiddleL20TiltActiveFrame
public import Sarkozy.SpectralD.TranslationFeatures

/-! The eighteen vectors in the feature frame are the actual expectations
under the independent physical core and pair laws, including their constants. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots Sarkozy.Recentering Sarkozy.PartV
open Protected.PrivatePin (fullLaw)
local notation "𝒮₆" => StarMatrix.supports (Fin 6)

def sites : Idx18→Finset (Fin 6)
  | .inl i => {i}
  | .inr T => T.val

def coreSites : Finset (Fin 6) := {0,1,4,5}
def pairSites : Finset (Fin 6) := {2,3}

theorem support_sites : ∀ i,sites i ⊆ if coreSide i then coreSites else pairSites := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

noncomputable def physicalFeature (i : Idx18) (z : ZMod p) (x : Fin 6→ZMod p) : ℝ :=
  match i with
  | .inl k => (if x k=z then (p:ℝ) else 0)-1
  | .inr T => (rp p)⁻¹*(StarMatrix.psi T.val z x-starMean T.val x)

theorem feature_local (i : Idx18) (z : ZMod p) (x y : Fin 6→ZMod p) (h : ∀ k∈sites i,x k=y k) :
    physicalFeature i z x=physicalFeature i z y := by
  cases i with
  | inl k => simp only [physicalFeature,h k (mem_singleton_self k)]
  | inr T =>
    have e (t : ZMod p) : (∏ k∈T.val,chiRe (t-x k))=∏ k∈T.val,chiRe (t-y k) :=
      prod_congr rfl (fun k hk=>by rw [h k hk])
    simp only [physicalFeature,StarMatrix.psi,starMean,starKer,e]

theorem actual_adj (μ : FiniteLaw (Fin 6→ZMod p)) (i : Idx18) (z : ZMod p) (f : (Fin 6→ZMod p)→ℝ) :
    StarMatrix.featAdj μ.weight 𝒮₆ (fun x=>(f x:ℂ)) (emb18 i) z=
      (μ.expect (fun x=>physicalFeature i z x*f x):ℂ) := by
  cases i with
  | inl k =>
    change (p:ℂ)*(∑ x,(μ.weight x:ℂ)*(if x k=z then (f x:ℂ) else 0))-StarMatrix.muE μ.weight (fun x=>(f x:ℂ))=_
    rw [StarMatrix.muE_ofReal]
    simp only [physicalFeature,FiniteLaw.expect,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro x _;split_ifs <;> push_cast <;> ring
  | inr T =>
    change ((rp p:ℝ):ℂ)⁻¹*((∑ x,(μ.weight x:ℂ)*(StarMatrix.psi T.val z x:ℂ)*(f x:ℂ))-
      ∑ x,(μ.weight x:ℂ)*(starMean T.val x:ℂ)*(f x:ℂ))=_
    simp only [physicalFeature,FiniteLaw.expect,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_inv,←sum_sub_distrib,mul_sum]
    exact sum_congr rfl (fun _ _=>by ring)

private theorem core_local (i : Group true) (z : ZMod p) (C : CoreT (ZMod p)) (b e : PairT (ZMod p)) :
    physicalFeature i.val z (labels (C,b))=physicalFeature i.val z (labels (C,e)) := by
  apply feature_local;intro k hk
  have h := support_sites i.val hk
  simp only [i.property,ite_true] at h
  fin_cases k <;> first | rfl | simp [coreSites] at h

private theorem pair_local (i : Group false) (z : ZMod p) (C D : CoreT (ZMod p)) (b : PairT (ZMod p)) :
    physicalFeature i.val z (labels (C,b))=physicalFeature i.val z (labels (D,b)) := by
  apply feature_local;intro k hk
  have h := support_sites i.val hk
  simp only [i.property,Bool.false_eq_true,ite_false] at h
  fin_cases k <;> first | rfl | simp [pairSites] at h

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def coreFeatureValue (i : Group true) (z : ZMod p) (C : CoreT (ZMod p)) :=
  physicalFeature i.val z (labels (C,Classical.ofNonempty))

noncomputable def pairFeatureValue (i : Group false) (z : ZMod p) (b : PairT (ZMod p)) :=
  physicalFeature i.val z (labels (Classical.ofNonempty,b))

theorem core_coordinate (h6 : 6≤Fintype.card (ZMod p)) (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (i : Group true) (z : ZMod p) :
    coefficients hne u v true i z=(coreLaw.expect (fun C=>coreFeatureValue i z C*u C):ℂ) := by
  change StarMatrix.featAdj (graphLaw G6 hne).weight 𝒮₆ (fun x=>(coreTest u x:ℂ)) (emb18 i.val) z=_
  rw [actual_adj,graphLaw_eq_halfLaw h6 hne,←halfLaw_core_marginal h6]
  apply congrArg Complex.ofReal
  apply halfLaw_expect_congr h6;intro x hx
  simp only [coreTest,(labels_mem x).mpr hx,↓reduceDIte,toHalf_labels]
  exact congrArg (·*u x.1) (core_local i z x.1 x.2 _)

theorem pair_coordinate (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (i : Group false) (z : ZMod p) :
    coefficients hne u v false i z=(pairLaw.expect (fun b=>pairFeatureValue i z b*v b):ℂ) := by
  change StarMatrix.featAdj (graphLaw G6 hne).weight 𝒮₆ (fun x=>(pairTest v x:ℂ)) (emb18 i.val) z=_
  rw [actual_adj,graphLaw_eq_halfLaw h6 hne,←halfLaw_pair_marginal (JointRows.PaleyGauss.chi_neg_one h3) h6]
  apply congrArg Complex.ofReal
  apply halfLaw_expect_congr h6;intro x hx
  simp only [pairTest,(labels_mem x).mpr hx,↓reduceDIte,toHalf_labels]
  exact congrArg (·*v x.2) (pair_local i z x.1 _ x.2)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
