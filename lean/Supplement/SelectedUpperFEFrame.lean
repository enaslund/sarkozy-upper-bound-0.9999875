module

public import Supplement.SelectedUpperFEGeometry
public import Sarkozy.SpectralD.GraphPivotCoarse
public import Sarkozy.SpectralD.Features
public import Sarkozy.SpectralD.TailCounts

/-! The FE22 feature frame uses the nine singleton sites and the six distinct
two-site stars. This file bounds the conditional pivot probabilities and the
Gram entries for those features in the actual half law. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE.Frame

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.SecondOrder
open scoped BigOperators ComplexConjugate symmDiff

abbrev Site := D.cut.Half
noncomputable abbrev nb := edgeNeighbours (twoLayerEdge typeF typeE) D.cut

theorem neighbors : D.Nset = nb := Nset_eq_edgeNeighbours D _ (fun u v =>
  mem_twoLayerGraph _ _ PartV.FType.F.rel_proper PartV.FType.E.rel_proper (u,v))

noncomputable def pairs : Finset (Finset Site) := (univ.image nb).filter (fun S => 2 ≤ S.card)

theorem pairs_card : pairs.card = 6 := by decide +kernel

theorem pair_size (S : pairs) : S.val.card = 2 := by
  revert S
  decide +kernel

theorem pair_nonempty (S : pairs) : S.val.Nonempty :=
  card_pos.mp (by rw [pair_size S]; norm_num)

variable {p : ℕ} [Fact p.Prime]

theorem pivot (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (j : Site) (x : Site → ZMod p)
    (t : ZMod p) (hx : (D.halfLaw hne).weight x ≠ 0) :
    condLaw (D.halfLaw hne).weight j x t ≤ 5 / p := by
  have hd : nbrCount D.halfGraph (univ.erase j) j = rowsDeg0 D.halfGraph j := by
    exact (rowsDeg0_eq_full_nbrCount _ _).symm
  have he : TraceMixing.coarseErr p (nbrCount D.halfGraph (univ.erase j) j) (Fintype.card Site) ≤
      1/1000 := by
    rw [← coarseError_eq_coarseErr (Nat.cast_nonneg p),hd,half_card]
    exact count_error hp j
  apply (graphWeight_condLaw_le_coarse hW D.halfGraph (D.half_nonempty hne) j (by linarith) x t hx).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  apply (div_le_iff₀ (by linarith)).mpr
  have hpow : (2:ℝ)^(nbrCount D.halfGraph (univ.erase j) j) ≤ 2^2 :=
    pow_le_pow_right₀ (by norm_num) (hd.le.trans (half_degree j))
  linarith

private theorem gram_scalar {r q x t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/16) (hq : q=r^2)
    (hx0 : 0 ≤ x) (hx : x ≤ 4*r) (ht : t ≤ 5*q) :
    Real.sqrt ((x^2+t)/(1-q)^2) ≤ 12*r := by
  have hq16 : q ≤ 1/256 := by nlinarith [sq_nonneg (r-1/16),mul_self_le_mul_self hr hr']
  have hs : (1/2:ℝ) ≤ 1-q := by linarith
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr ?_⟩
  have hx2 := sq_le_sq' (by linarith : -(4*r) ≤ x) hx
  have hd := sq_le_sq' (by linarith : -(1-q) ≤ 1/2) hs
  have hm := mul_le_mul_of_nonneg_left hd (sq_nonneg (12*r))
  nlinarith only [hm,hx2,ht,hq,sq_nonneg r]

omit [Fact p.Prime] in
private theorem inv_le_rate (hp : 2^46 ≤ p) : (p:ℝ)⁻¹ ≤ rp p / 16 := by
  rw [← rp_sq]
  have hr := rate hp
  have h0 : 0 ≤ rp p := by unfold rp; positivity
  have h1 : rp p ≤ 1/16 := by change (Real.sqrt p)⁻¹ ≤ _; linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

omit [Fact p.Prime] in
private theorem a_bound (hp : 2^46 ≤ p) {k : ℕ} (hk : k ≤ 4) :
    0 ≤ aConst p k ∧ aConst p k ≤ 3*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hq := inv_le_rate hp
  interval_cases k <;> norm_num [aConst] <;> first | constructor <;> linarith | linarith

omit [Fact p.Prime] in
private theorem star_scalar (hp : 2^46 ≤ p) (S T : pairs) :
    Real.sqrt (((aConst p (S.val ∆ T.val).card + (((S.val ∩ T.val).card : ℝ) +
      ((S.val.card : ℝ)-1)*((T.val.card : ℝ)-1))*(p:ℝ)⁻¹)^2 +
      (p:ℝ)⁻¹*(5-1))/(1-(p:ℝ)⁻¹)^2) ≤ 12*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' : rp p ≤ 1/16 := (rate hp).trans (by norm_num)
  have hdiff : (S.val ∆ T.val).card ≤ 4 :=
    (card_le_card symmDiff_subset_union).trans ((card_union_le ..).trans (by rw [pair_size S,pair_size T]))
  have hc : ((S.val ∩ T.val).card : ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card (inter_subset_left (s₁:=S.val) (s₂:=T.val))).trans_eq (pair_size S)
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have ha := a_bound hp hdiff
  have ha0 := ha.1
  rw [pair_size S,pair_size T]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num,one_mul]
  apply gram_scalar hr hr' (rp_sq.symm) (by positivity) _ (by linarith)
  have hm := mul_le_mul_of_nonneg_right (by linarith : ((S.val ∩ T.val).card:ℝ)+1 ≤ 3) hq0
  linarith [inv_le_rate hp]

omit [Fact p.Prime] in
private theorem vertex_scalar (hp : 2^46 ≤ p) :
    Real.sqrt ((p:ℝ)⁻¹*(1+(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2) ≤ 12*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' : rp p ≤ 1/16 := (rate hp).trans (by norm_num)
  have hq := inv_le_rate hp
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have h := gram_scalar (x:=0) (t:=(p:ℝ)⁻¹*(1+(p:ℝ)⁻¹)) hr hr' rp_sq.symm (le_refl _)
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left (by linarith : 1+(p:ℝ)⁻¹ ≤ 5) hq0])
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_add] using h

omit [Fact p.Prime] in
private theorem outside_scalar (hp : 2^46 ≤ p) :
    Real.sqrt ((rp p^2*(1+rp p)^2+4*(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2) ≤ 12*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' : rp p ≤ 1/16 := (rate hp).trans (by norm_num)
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  rw [← mul_pow]
  apply gram_scalar hr hr' rp_sq.symm (by positivity) _ (by linarith)
  have h := mul_le_mul_of_nonneg_left (by linarith : 1+rp p ≤ 4) hr
  linarith

omit [Fact p.Prime] in
private theorem member_scalar (hp : 2^46 ≤ p) :
    Real.sqrt (((p:ℝ)⁻¹ * rp p^2 + ((p:ℝ)⁻¹)^2)/(1-(p:ℝ)⁻¹)^2) ≤ 12*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' : rp p ≤ 1/16 := (rate hp).trans (by norm_num)
  have hq := inv_le_rate hp
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  rw [add_comm]
  apply gram_scalar hr hr' rp_sq.symm hq0 (by linarith)
  have hs := mul_self_le_mul_self hr hr'
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : rp p ^ 2 ≤ 5) hq0]

abbrev Index := Site ⊕ pairs

private theorem mixed_entry (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (i : Site) (S : pairs)
    (h h' : ZMod p → ℂ) (hh' : meanC h' = 0) :
    ‖∑ x, ((D.halfLaw hne).weight x : ℂ) * (conj (kerMap (featKer pairs (Sum.inl i)) h x) *
      kerMap (featKer pairs (Sum.inr S)) h' x)‖ ≤
      (12*rp p)*Real.sqrt (l2sq h)*Real.sqrt (l2sq h') := by
  obtain ⟨h0,h1,hinv,hinj⟩ := graphWeight_hyps D.halfGraph (D.half_nonempty hne)
  by_cases hi : i ∈ S.val
  · have he := feat_vert_star_mem_entry (by omega : p ≠ 2) hp3 hW _ h0 h1 hinv hinj
      pairs i S (pair_size S).ge hi h h' hh'
    rw [pair_size S] at he
    norm_num only [aConst, Nat.reduceSub, Nat.cast_ofNat, Nat.reduceLeDiff, ↓reduceIte,
      zero_add,show (2:ℝ)-1=1 by norm_num,one_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (member_scalar hp) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · have he := feat_vert_star_out_entry (by omega : p ≠ 2) hp3 hW _ h0 h1 hinv hinj
      pairs i S (pair_nonempty S) hi h h' hh'
    rw [pair_size S] at he
    norm_num only [Nat.cast_ofNat, show (2:ℝ)-1=1 by norm_num,one_mul,show (2:ℝ)^2=4 by norm_num] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (outside_scalar hp) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem entry (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (a b : Index) (hab : a ≠ b)
    (h h' : ZMod p → ℂ) (hh : meanC h = 0) (hh' : meanC h' = 0) :
    ‖∑ x, ((D.halfLaw hne).weight x : ℂ) * (conj (kerMap (featKer pairs a) h x) *
      kerMap (featKer pairs b) h' x)‖ ≤ (12*rp p)*Real.sqrt (l2sq h)*Real.sqrt (l2sq h') := by
  obtain ⟨h0,h1,hinv,hinj⟩ := graphWeight_hyps D.halfGraph (D.half_nonempty hne)
  rcases a with i | S <;> rcases b with j | T
  · have he := feat_vert_vert_entry (by omega : p ≠ 2) hp3 _ h0 h1 hinv hinj pairs
      (fun h => hab (congrArg Sum.inl h)) h h' hh'
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (vertex_scalar hp) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · exact mixed_entry hp hp3 hW hne i T h h' hh'
  · rw [←Complex.norm_conj, map_sum]
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    convert mixed_entry hp hp3 hW hne j S h' h hh using 1
    · congr 1
      apply sum_congr rfl
      intro x _
      ring
    · ring
  · have hneS : S.val ≠ T.val := fun hv => hab (congrArg Sum.inr (Subtype.ext hv))
    obtain ⟨j,hj⟩ := symmDiff_nonempty.mpr hneS
    have he := feat_star_star_entry (by omega : p ≠ 2) hp3 hW _ h0 h1 hinv hinj pairs
      S T (pair_nonempty S) (pair_nonempty T) hneS hj (pivot hp hW hne j) h h' hh'
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (star_scalar hp S T) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- The synthesis bound for the full fifteen-feature FE22 frame in the physical half law. -/
theorem synthesis (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (h : Index → ZMod p → ℂ)
    (hh : ∀ a, meanC (h a) = 0) :
    ∑ x, (D.halfLaw hne).weight x * ‖∑ a, kerMap (featKer pairs a) (h a) x‖^2 ≤
      (1+180*rp p) * ∑ a, l2sq (h a) := by
  obtain ⟨h0,h1,hinv,hinj⟩ := graphWeight_hyps D.halfGraph (D.half_nonempty hne)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hcard : Fintype.card Index = 15 := by change Fintype.card (Site ⊕ pairs) = 15; rw [Fintype.card_sum, half_card,Fintype.card_coe,pairs_card]
  apply features_synthesis (by omega) hp3 _ h0 h1 hinv hinj pairs (fun S hS => pair_nonempty ⟨S,hS⟩)
    (fun _ _ => 12*rp p) (fun _ _ => by positivity) _ (entry hp hp3 hW hne) h hh
  intro t _
  apply quad_le_rowSum _ (fun _ _ => by positivity) (fun _ _ => rfl)
  intro a
  simp only [sum_const,card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat]
  linarith

end Sarkozy.RecordInduction.UpperPrime.FE.Frame
