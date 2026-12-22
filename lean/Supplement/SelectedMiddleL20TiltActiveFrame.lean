module

public import Supplement.SelectedMiddleL20TiltReducedBlocks
public import Sarkozy.PositiveRoots.CoherentFrame
public import Sarkozy.SpectralD.StarMatrixReal

/-! A physical Bessel bound for the eighteen individual chamber features.
Only fifteen core features and three private features are active, and their
independent marginal analyses can be estimated separately. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots Sarkozy.Recentering Sarkozy.PartV Sarkozy.Cuts
open scoped ComplexConjugate
local notation "𝒮₆" => StarMatrix.supports (Fin 6)
variable {p : ℕ} [Fact p.Prime]

def coreSide : Idx18→Bool
  | .inl i => i != 2 && i != 3
  | .inr S => decide (S.val ≠ {2,3})

abbrev Group (s : Bool) := {i : Idx18 // coreSide i=s}
def toIdx {s : Bool} (i : Group s) : Idx := emb18 i.val

theorem toIdx_injective (s : Bool) : Function.Injective (toIdx (s:=s)) := by
  cases s <;> decide +kernel

def offCount (s : Bool) : ℕ := if s then 14 else 2

theorem group_card (s : Bool) : Fintype.card (Group s)=offCount s+1 := by
  cases s <;> decide +kernel

private theorem row_sum (s : Bool) (r : ℝ) (i : Group s) :
    (∑ j : Group s, if i=j then 0 else 7*r)=7*(offCount s:ℝ)*r := by
  calc _ = ∑ j : Group s, (7*r-if i=j then 7*r else 0) := by
            apply sum_congr rfl;intro j _;split_ifs <;> ring
       _ = _ := by rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,group_card];simp;ring

theorem graph_group_synthesis (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) (s : Bool)
    (f : Group s→ZMod p→ℂ) (hf : ∀ i,meanC (f i)=0) :
    (∑ x,graphWeight G6 hne x*‖∑ i,kerMap (featKer 𝒮₆ (toIdx i)) (f i) x‖^2) ≤
      (1+7*(offCount s:ℝ)*rp p)*∑ i,l2sq (f i) := by
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps G6 hne
  apply synthesis_bound (graphWeight G6 hne) (fun i : Group s=>featKer 𝒮₆ (toIdx i))
    (fun _ _=>7*rp p) (fun _ _=>mul_nonneg (by norm_num) rp_nonneg) (fun _ _=>rfl)
    (fun i=>(row_sum s (rp p) i).le) _ _ f hf
  · intro i
    exact feat_diag (by omega) h3 _ h0 h1 hi hj 𝒮₆
      (fun S hS=>CoherentFrame.support_nonempty ⟨S,hS⟩) (toIdx i)
  · intro i j hij
    exact CoherentFrame.graph_feature_entry w hp h3 G6 hne CoherentFrame.g6_degree
      (toIdx i) (toIdx j) ((toIdx_injective s).ne hij)

theorem graph_group_analysis (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) (s : Bool) (g : (Fin 6→ZMod p)→ℂ) :
    (∑ i : Group s,l2sq (StarMatrix.featAdj (graphWeight G6 hne) 𝒮₆ g (toIdx i))) ≤
      (1+7*(offCount s:ℝ)*rp p)*(∑ x,graphWeight G6 hne x*‖g x‖^2) := by
  refine StarMatrix.sum_l2sq_adj_le (graphWeight G6 hne) (graphWeight_nonneg G6 hne)
    (fun i : Group s=>StarMatrix.featKer 𝒮₆ (toIdx i)) _ g (by positivity [rp_nonneg (p:=p)])
    (fun i=>StarMatrix.meanC_featAdj _ _ _ _) (fun i=>StarMatrix.featKer_adjoint _ _ _ _) ?_
  intro h hh
  simp only [StarMatrix.featKer_eq_features]
  exact graph_group_synthesis hp h3 w hne s h hh

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

noncomputable def coreTest (u : CoreT (ZMod p)→ℝ) (x : Fin 6→ZMod p) : ℝ :=
  if hx : x∈injLabellings (ZMod p) G6 then u (toHalf x hx).1 else 0

noncomputable def pairTest (v : PairT (ZMod p)→ℝ) (x : Fin 6→ZMod p) : ℝ :=
  if hx : x∈injLabellings (ZMod p) G6 then v (toHalf x hx).2 else 0

theorem core_energy (h6 : 6≤Fintype.card (ZMod p)) (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) :
    (∑ x,graphWeight G6 hne x*‖((coreTest u x:ℝ):ℂ)‖^2)=nrm coreLaw u^2 := by
  change (∑ x,(graphLaw G6 hne).weight x*‖((coreTest u x:ℝ):ℂ)‖^2)=_
  rw [StarMatrix.real_energy,graphLaw_eq_halfLaw h6 hne,nrm_sq_expect,←halfLaw_core_marginal h6]
  apply halfLaw_expect_congr h6;intro x hx
  simp only [coreTest,(labels_mem x).mpr hx,↓reduceDIte,toHalf_labels]

theorem pair_energy (h3 : p%4=3) (h6 : 6≤Fintype.card (ZMod p)) (hne : (injLabellings (ZMod p) G6).Nonempty)
    (v : PairT (ZMod p)→ℝ) :
    (∑ x,graphWeight G6 hne x*‖((pairTest v x:ℝ):ℂ)‖^2)=nrm pairLaw v^2 := by
  change (∑ x,(graphLaw G6 hne).weight x*‖((pairTest v x:ℝ):ℂ)‖^2)=_
  rw [StarMatrix.real_energy,graphLaw_eq_halfLaw h6 hne,nrm_sq_expect,
    ←halfLaw_pair_marginal (JointRows.PaleyGauss.chi_neg_one h3) h6]
  apply halfLaw_expect_congr h6;intro x hx
  simp only [pairTest,(labels_mem x).mpr hx,↓reduceDIte,toHalf_labels]

noncomputable def coefficients (hne : (injLabellings (ZMod p) G6).Nonempty)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) (s : Bool) (i : Group s) : ZMod p→ℂ :=
  StarMatrix.featAdj (graphWeight G6 hne) 𝒮₆ (fun x=>if s then (coreTest u x:ℂ) else (pairTest v x:ℂ)) (toIdx i)

/-- The off-diagonal Gram prices yield 98r on the core and 14r on the private pair. -/
theorem physical_analysis (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    (∑ i,l2sq (coefficients hne u v true i))+(∑ i,l2sq (coefficients hne u v false i)) ≤
      (1+98*rp p)*nrm coreLaw u^2+(1+14*rp p)*nrm pairLaw v^2 := by
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card];omega
  have c := graph_group_analysis hp h3 w hne true (fun x=>(coreTest u x:ℂ))
  have b := graph_group_analysis hp h3 w hne false (fun x=>(pairTest v x:ℂ))
  rw [core_energy h6 hne] at c
  rw [pair_energy h3 h6 hne] at b
  simp only [coefficients,ite_true]
  norm_num [offCount] at c b
  exact add_le_add c b

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
