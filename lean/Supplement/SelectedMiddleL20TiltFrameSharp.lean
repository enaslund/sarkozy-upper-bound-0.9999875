module

public import Supplement.SelectedMiddleL20TiltFramePrices
public import Supplement.SelectedMiddleL20TiltActiveCubic
public import Supplement.SelectedMiddleL20TiltActiveCoordinates

/-! The eighteen actual feature Grams with their support-sensitive prices.
The least-eigenvalue estimate for the selected cubic matrices therefore pays
32r on the fifteen core coordinates and 3r on the three private coordinates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots Sarkozy.Recentering Sarkozy.PartV
open scoped ComplexConjugate symmDiff
local notation "𝒮₆" => StarMatrix.supports (Fin 6)
variable {p : ℕ} [Fact p.Prime]

private theorem promote {a b c d : ℝ} (h : a≤b) (hc : 0≤c) (hd : 0≤d) : a*c*d≤b*c*d :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc) hd

theorem single_entry (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) (i : Fin 6) (S : ↥twelve)
    (f g : ZMod p→ℂ) (hg : meanC g=0) :
    ‖∑ x,(graphWeight G6 hne x:ℂ)*(conj (kerMap (featKer twelve (.inl i)) f x)*kerMap (featKer twelve (.inr S)) g x)‖ ≤
      ((singleStar i S.val:ℝ)*rp p)*Real.sqrt (l2sq f)*Real.sqrt (l2sq g) := by
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps G6 hne
  obtain ⟨hk,hk4⟩ := support_geometry.1 S
  by_cases hmem : i∈S.val
  · simp only [singleStar,ite_eq_left hmem]
    apply (feat_vert_star_mem_entry (by omega) h3 w _ h0 h1 hi hj twelve i S hk hmem f g hg).trans
    exact promote (vs_mem_price hp hk hk4) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · simp only [singleStar,ite_eq_right hmem]
    apply (feat_vert_star_out_entry (by omega) h3 w _ h0 h1 hi hj twelve i S
      (card_pos.mp (by omega)) hmem f g hg).trans
    exact promote (vs_out_price hp hk hk4) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem sharp_entry (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) (s : Bool) (a b : Idx18)
    (ha : coreSide a=s) (hb : coreSide b=s) (hab : a≠b) (f g : ZMod p→ℂ) (hf : meanC f=0) (hg : meanC g=0) :
    ‖∑ x,(graphWeight G6 hne x:ℂ)*(conj (kerMap (featKer twelve a) f x)*kerMap (featKer twelve b) g x)‖ ≤
      ((scale a b:ℝ)*rp p)*Real.sqrt (l2sq f)*Real.sqrt (l2sq g) := by
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps G6 hne
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have hn : i≠j := fun e=>hab (congrArg Sum.inl e)
      apply (feat_vert_vert_entry (by omega) h3 _ h0 h1 hi hj twelve hn f g hg).trans
      exact promote (vv_price hp) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    | inr T => exact single_entry hp h3 w hne i T f g hg
  | inr S =>
    cases b with
    | inl i =>
      rw [Overlap.norm_sum_conj_swap]
      exact (single_entry hp h3 w hne i S g f hf).trans_eq (by unfold scale;ring)
    | inr T =>
      obtain ⟨hk,hk4⟩ := support_geometry.1 S
      obtain ⟨hl,hl4⟩ := support_geometry.1 T
      obtain ⟨hd,hc⟩ := support_geometry.2 s ⟨.inr S,ha⟩ ⟨.inr T,hb⟩ S T rfl rfl
      have st : S.val≠T.val := fun e=>hab (congrArg Sum.inr (Subtype.ext e))
      obtain ⟨j,hj'⟩ := symmDiff_nonempty.mpr st
      apply (feat_star_star_entry (by omega) h3 w _ h0 h1 hi hj twelve S T
        (card_pos.mp (by omega)) (card_pos.mp (by omega)) st hj'
        (pivot hp w hne j) f g hg).trans
      exact promote (ss_price hp hk hk4 hl hl4 hd hc) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem sharp_synthesis (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) (s : Bool)
    (f : Group s→ZMod p→ℂ) (hf : ∀ i,meanC (f i)=0) :
    (∑ x,graphWeight G6 hne x*‖∑ i,kerMap (featKer 𝒮₆ (toIdx i)) (f i) x‖^2) ≤
      (1+(groupPrice s:ℝ)*rp p)*∑ i,l2sq (f i) := by
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps G6 hne
  let cost (a b : Group s) := (scale a.val b.val:ℝ)*rp p
  apply synthesis_bound (graphWeight G6 hne) (fun a : Group s=>featKer 𝒮₆ (toIdx a))
    cost (fun _ _=>mul_nonneg (Nat.cast_nonneg _) rp_nonneg)
    (fun a b=>by dsimp only [cost];rw [scale_symmetric a.val b.val]) _ _ _ f hf
  · intro a
    have h : (∑ b : Group s,((if a=b then 0 else scale a.val b.val : ℕ):ℝ))≤(groupPrice s:ℝ) := by
      exact_mod_cast row_price s a
    have q := mul_le_mul_of_nonneg_right h (rp_nonneg (p:=p))
    rw [sum_mul] at q
    apply le_trans (le_of_eq _) q
    refine sum_congr rfl fun b _=>?_;by_cases e : a=b <;> simp [e,cost]
  · intro i
    exact feat_diag (by omega) h3 _ h0 h1 hi hj 𝒮₆
      (fun S hS=>CoherentFrame.support_nonempty ⟨S,hS⟩) (toIdx i)
  · have e (i : Group s) : featKer (p:=p) 𝒮₆ (toIdx i)=featKer twelve i.val := by
      rcases i with ⟨i,_⟩;cases i <;> rfl
    intro a b hab f g hf hg
    simp only [e]
    exact sharp_entry hp h3 w hne s a.val b.val a.property b.property (fun k=>hab (Subtype.ext k)) f g hf hg

theorem sharp_analysis (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) (s : Bool) (g : (Fin 6→ZMod p)→ℂ) :
    (∑ i : Group s,l2sq (StarMatrix.featAdj (graphWeight G6 hne) 𝒮₆ g (toIdx i))) ≤
      (1+(groupPrice s:ℝ)*rp p)*(∑ x,graphWeight G6 hne x*‖g x‖^2) := by
  refine StarMatrix.sum_l2sq_adj_le (graphWeight G6 hne) (graphWeight_nonneg G6 hne)
    (fun i : Group s=>StarMatrix.featKer 𝒮₆ (toIdx i)) _ g (by positivity [rp_nonneg (p:=p)])
    (fun i=>StarMatrix.meanC_featAdj _ _ _ _) (fun i=>StarMatrix.featKer_adjoint _ _ _ _) ?_
  intro h hh;simp only [StarMatrix.featKer_eq_features];exact sharp_synthesis hp h3 w hne s h hh

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem physical_sharp (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    (∑ i,l2sq (joint hne u v i)) ≤ (1+32*rp p)*nrm coreLaw u^2+(1+3*rp p)*nrm pairLaw v^2 := by
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card];omega
  have c := sharp_analysis hp h3 w hne true (fun x=>(coreTest u x:ℂ))
  have b := sharp_analysis hp h3 w hne false (fun x=>(pairTest v x:ℂ))
  rw [core_energy h6 hne] at c;rw [pair_energy h3 h6 hne] at b
  rw [Fintype.sum_sum_type]
  norm_num [groupPrice] at c b
  exact add_le_add c b

theorem sharp_cubic (hp : 2^30≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) G6).Nonempty) {lam g : ℝ} (hlam : 0≤lam) (hlam2 : lam^2≤234)
    (hg : 0<g) (hcubic : 0≤3*g^3+lam*g^2-90*g-26*lam)
    (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    -(g*rp p)*((1+32*rp p)*nrm coreLaw u^2+(1+3*rp p)*nrm pairLaw v^2) ≤ moduleForm hne lam u v := by
  let J := joint hne u v
  have lead (x : Both→ℂ) : -g*(∑ i,‖x i‖^2)≤(qform (StarMatrix.matI (realMatrix lam) (imagMatrix lam)) x).re := by
    rw [matrix];exact lower_bound_submatrix (Mlam lam) embedding (Mlam_lower hlam hlam2 hg hcubic) x
  have mean (i : Both) : meanC (J i)=0 := by cases i <;> apply StarMatrix.meanC_featAdj
  have b := StarMatrix.blockForm_lower (by omega : p≠2) h3 _ _ lead J mean
  have c := mul_le_mul_of_nonpos_left (physical_sharp hp h3 w hne u v) (neg_nonpos.mpr hg.le)
  apply (mul_le_mul_of_nonneg_left (c.trans b) (rp_nonneg (p:=p))).trans' ?_
  apply le_of_eq;ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
