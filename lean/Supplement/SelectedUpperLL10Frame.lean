module

public import Supplement.SelectedUpperLL10Geometry
public import Sarkozy.SpectralD.GraphPivotCoarse
public import Sarkozy.SpectralD.Features
public import Sarkozy.SpectralD.TailCounts

/-! Gram entries in the physical LL10 half laws. The features are the
eighteen singleton sites and every distinct star support of size at least two. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.LL10.Frame

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.SecondOrder
open scoped BigOperators ComplexConjugate symmDiff

abbrev featurePrice := 15210
def rawPrice : ℚ := 979/100
theorem rawPrice_nonneg : 0 ≤ rawPrice := by decide +kernel

noncomputable abbrev nb := edgeNeighbours (twoLayerEdge typeL typeL) D.cut
theorem neighbors : D.Nset = nb := Nset_eq_edgeNeighbours _ _ mem_edge
noncomputable def pairs : Finset (Finset Site) := (univ.biUnion (fun i => (nb i).powerset)).filter (fun S => 2 ≤ S.card)

private theorem nb_size (i : Site) : (nb i).card ≤ 6 := by
  have h := cross_degree i
  rw [neighbors] at h
  exact h

theorem pairs_card_le : pairs.card ≤ 1152 := by
  apply (card_filter_le ..).trans
  have h := card_biUnion_le_card_mul univ (fun i : Site => (nb i).powerset) 64 (fun i _ => by
    rw [card_powerset]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (nb_size i))
  rw [card_univ,show Fintype.card Site=18 from half_card] at h
  exact h

theorem pair_size (S : pairs) : 2 ≤ S.val.card ∧ S.val.card ≤ 6 := by
  have hm := mem_filter.mp S.2
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm.1
  exact ⟨hm.2,(card_le_card (mem_powerset.mp hi)).trans (nb_size i)⟩

theorem pair_nonempty (S : pairs) : S.val.Nonempty :=
  card_pos.mp (by have := (pair_size S).1; omega)

variable {p : ℕ} [Fact p.Prime]

theorem pivot (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (j : Site) (x : Site → ZMod p)
    (t : ZMod p) (hx : (D.halfLaw hne).weight x ≠ 0) :
    condLaw (D.halfLaw hne).weight j x t ≤ 33 / p := by
  have hd : nbrCount D.halfGraph (univ.erase j) j = rowsDeg0 D.halfGraph j := by
    exact (rowsDeg0_eq_full_nbrCount _ _).symm
  have he : TraceMixing.coarseErr p (nbrCount D.halfGraph (univ.erase j) j) (Fintype.card Site) ≤
      1/1000 := by
    rw [← coarseError_eq_coarseErr (Nat.cast_nonneg p),hd,half_card]
    exact (count_error hp j).trans (by norm_num)
  apply (graphWeight_condLaw_le_coarse hW D.halfGraph (D.half_nonempty hne) j (by linarith) x t hx).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  apply (div_le_iff₀ (by linarith)).mpr
  have hpow : (2:ℝ)^(nbrCount D.halfGraph (univ.erase j) j) ≤ 2^5 :=
    pow_le_pow_right₀ (by norm_num) (hd.le.trans (half_degree j))
  linarith

private theorem gram_scalar {r q x t A B : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/1024) (hq : q=r^2)
    (hx0 : 0 ≤ x) (hx : x ≤ A*r) (ht : t ≤ B*q) (hAB : A^2+B ≤ 157) :
    Real.sqrt ((x^2+t)/(1-q)^2) ≤ 13*r := by
  have hq16 : q ≤ 1/256 := by nlinarith [mul_self_le_mul_self hr hr']
  have hs : (99/100:ℝ) ≤ 1-q := by linarith
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr ?_⟩
  have hx2 := pow_le_pow_left₀ hx0 hx 2
  have hd := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99/100) hs 2
  have hm := mul_le_mul_of_nonneg_left hd (sq_nonneg (13*r))
  have hAB' := mul_le_mul_of_nonneg_right hAB (sq_nonneg r)
  rw [hq] at ht
  nlinarith only [hm,hx2,ht,hAB',sq_nonneg r]

omit [Fact p.Prime] in
private theorem inv_le_rate (hp : 2^46 ≤ p) : (p:ℝ)⁻¹ ≤ rp p / 1024 := by
  rw [← rp_sq]
  have hr := FE.rate hp
  have h0 : 0 ≤ rp p := by unfold rp; positivity
  have h1 : rp p ≤ 1/1024 := by change (Real.sqrt p)⁻¹ ≤ _; linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

omit [Fact p.Prime] in
private theorem a_bound (hp : 2^46 ≤ p) {k : ℕ} (hk : k ≤ 12) :
    0 ≤ aConst p k ∧ aConst p k ≤ 11*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hq := inv_le_rate hp
  interval_cases k <;> norm_num [aConst] <;> first | constructor <;> linarith | linarith

omit [Fact p.Prime] in
private theorem star_scalar (hp : 2^46 ≤ p) (S T : pairs) :
    Real.sqrt (((aConst p (S.val ∆ T.val).card + (((S.val ∩ T.val).card : ℝ) +
      ((S.val.card : ℝ)-1)*((T.val.card : ℝ)-1))*(p:ℝ)⁻¹)^2 +
      (p:ℝ)⁻¹*(33-1))/(1-(p:ℝ)⁻¹)^2) ≤ 13*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' : rp p ≤ 1/1024 := (FE.rate hp).trans (by norm_num)
  have hs := pair_size S
  have ht := pair_size T
  have hdiff : (S.val ∆ T.val).card ≤ 12 :=
    (card_le_card symmDiff_subset_union).trans ((card_union_le ..).trans (by omega))
  have hcNat : (S.val ∩ T.val).card ≤ 6 := (card_le_card (inter_subset_left (s₁:=S.val) (s₂:=T.val))).trans hs.2
  have hc : ((S.val ∩ T.val).card:ℝ) ≤ 6 := by exact_mod_cast hcNat
  have hs1 : 0 ≤ (S.val.card:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ S.val.card by omega))
  have ht1 : 0 ≤ (T.val.card:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ T.val.card by omega))
  have hs2 : (S.val.card:ℝ)-1 ≤ 5 := by
    have ha : (S.val.card:ℝ) ≤ 6 := by exact_mod_cast hs.2
    linarith
  have ht2 : (T.val.card:ℝ)-1 ≤ 5 := by
    have ha : (T.val.card:ℝ) ≤ 6 := by exact_mod_cast ht.2
    linarith
  have hprod := mul_le_mul hs2 ht2 ht1 (by norm_num)
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  obtain ⟨ha0,ha⟩ := a_bound hp hdiff
  apply gram_scalar (A:=111/10) (B:=33) hr hr' rp_sq.symm (by positivity) _ (by linarith) (by norm_num)
  have hm := mul_le_mul_of_nonneg_right (by linarith : ((S.val ∩ T.val).card:ℝ) +
    ((S.val.card:ℝ)-1)*((T.val.card:ℝ)-1) ≤ 31) hq0
  linarith [inv_le_rate hp]

omit [Fact p.Prime] in
private theorem vertex_scalar (hp : 2^46 ≤ p) :
    Real.sqrt ((p:ℝ)⁻¹*(1+(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2) ≤ 13*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' : rp p ≤ 1/1024 := (FE.rate hp).trans (by norm_num)
  have hq := inv_le_rate hp
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have h := gram_scalar (A:=1) (B:=10) (x:=0) (t:=(p:ℝ)⁻¹*(1+(p:ℝ)⁻¹)) hr hr' rp_sq.symm (le_refl _)
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left (by linarith : 1+(p:ℝ)⁻¹ ≤ 10) hq0]) (by norm_num)
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_add] using h

omit [Fact p.Prime] in
private theorem outside_scalar (hp : 2^46 ≤ p) (S : pairs) :
    Real.sqrt ((rp p^2*(1+((S.val.card:ℝ)-1)*rp p)^2+(S.val.card:ℝ)^2*(p:ℝ)⁻¹)/
      (1-(p:ℝ)⁻¹)^2) ≤ 13*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' : rp p ≤ 1/1024 := (FE.rate hp).trans (by norm_num)
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  obtain ⟨h2,h3⟩ := pair_size S
  have h2' : (2:ℝ) ≤ S.val.card := by exact_mod_cast h2
  have h3' : (S.val.card:ℝ) ≤ 6 := by exact_mod_cast h3
  have hL : 0 ≤ (S.val.card:ℝ)-1 := by linarith
  have hM := mul_le_mul_of_nonneg_right (by linarith : (S.val.card:ℝ)-1 ≤ 5) hr
  rw [←mul_pow]
  apply gram_scalar (A:=2) (B:=36) hr hr' rp_sq.symm (by positivity) _ _ (by norm_num)
  · have hv := mul_le_mul_of_nonneg_left (by linarith : 1+((S.val.card:ℝ)-1)*rp p ≤ 2) hr
    linarith
  · have hc := pow_le_pow_left₀ (Nat.cast_nonneg S.val.card) h3' 2
    have hm := mul_le_mul_of_nonneg_right (by linarith : (S.val.card:ℝ)^2 ≤ 36) hq0
    linarith

omit [Fact p.Prime] in
private theorem member_scalar (hp : 2^46 ≤ p) (S : pairs) :
    Real.sqrt (((p:ℝ)⁻¹*(((S.val.card:ℝ)-1)*rp p)^2+
      (aConst p (S.val.card-1)+(p:ℝ)⁻¹)^2)/(1-(p:ℝ)⁻¹)^2) ≤ 13*rp p := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' : rp p ≤ 1/1024 := (FE.rate hp).trans (by norm_num)
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  obtain ⟨h2,h3⟩ := pair_size S
  have hj : S.val.card-1 ≤ 5 := by omega
  have ha : 0 ≤ aConst p (S.val.card-1) ∧ aConst p (S.val.card-1) ≤ 4*rp p := by
    generalize S.val.card-1 = m at hj ⊢
    have hb := inv_le_rate hp
    interval_cases m <;> norm_num [aConst] <;> first | constructor <;> linarith only [hr,hb,hq0] | linarith only [hr,hb,hq0]
  have hc' : (S.val.card:ℝ) ≤ 6 := by exact_mod_cast h3
  have hc'' : (2:ℝ) ≤ S.val.card := by exact_mod_cast h2
  have hM := mul_le_mul_of_nonneg_right (by linarith : (S.val.card:ℝ)-1 ≤ 5) hr
  rw [add_comm]
  apply gram_scalar (A:=5) (B:=26) hr hr' rp_sq.symm (by linarith [ha.1]) (by linarith [ha.2,inv_le_rate hp]) _ (by norm_num)
  have hv := sq_le_sq' (by have := mul_nonneg (by linarith : 0 ≤ (S.val.card:ℝ)-1) hr; linarith :
    -(5:ℝ) ≤ ((S.val.card:ℝ)-1)*rp p) (by linarith : ((S.val.card:ℝ)-1)*rp p ≤ 5)
  have h := mul_le_mul_of_nonneg_left (by linarith : (((S.val.card:ℝ)-1)*rp p)^2 ≤ 26) hq0
  linarith

abbrev Index := Site ⊕ pairs

private theorem mixed_entry (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (i : Site) (S : pairs)
    (h h' : ZMod p → ℂ) (hh' : meanC h' = 0) :
    ‖∑ x, ((D.halfLaw hne).weight x : ℂ) * (conj (kerMap (featKer pairs (Sum.inl i)) h x) *
      kerMap (featKer pairs (Sum.inr S)) h' x)‖ ≤
      (13*rp p)*Real.sqrt (l2sq h)*Real.sqrt (l2sq h') := by
  obtain ⟨h0,h1,hinv,hinj⟩ := graphWeight_hyps D.halfGraph (D.half_nonempty hne)
  by_cases hi : i ∈ S.val
  · have he := feat_vert_star_mem_entry (by omega : p ≠ 2) hp3 hW _ h0 h1 hinv hinj
      pairs i S (pair_size S).1 hi h h' hh'
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (member_scalar hp S) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · have he := feat_vert_star_out_entry (by omega : p ≠ 2) hp3 hW _ h0 h1 hinv hinj
      pairs i S (pair_nonempty S) hi h h' hh'
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (outside_scalar hp S) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem entry (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (a b : Index) (hab : a ≠ b)
    (h h' : ZMod p → ℂ) (hh : meanC h = 0) (hh' : meanC h' = 0) :
    ‖∑ x, ((D.halfLaw hne).weight x : ℂ) * (conj (kerMap (featKer pairs a) h x) *
      kerMap (featKer pairs b) h' x)‖ ≤ (13*rp p)*Real.sqrt (l2sq h)*Real.sqrt (l2sq h') := by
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

/-- Synthesis in the physical half law for the eighteen singletons and 564 larger LL10 stars. -/
theorem synthesis (hp : 2^46 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (h : Index → ZMod p → ℂ)
    (hh : ∀ a, meanC (h a) = 0) :
    ∑ x, (D.halfLaw hne).weight x * ‖∑ a, kerMap (featKer pairs a) (h a) x‖^2 ≤
      (1+(featurePrice:ℝ)*rp p) * ∑ a, l2sq (h a) := by
  obtain ⟨h0,h1,hinv,hinj⟩ := graphWeight_hyps D.halfGraph (D.half_nonempty hne)
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hcard : Fintype.card Index ≤ 1170 := by
    change Fintype.card (Site ⊕ pairs) ≤ 1170
    rw [Fintype.card_sum,half_card,Fintype.card_coe]
    have h := pairs_card_le
    omega
  apply features_synthesis (by omega) hp3 _ h0 h1 hinv hinj pairs (fun S hS => pair_nonempty ⟨S,hS⟩)
    (fun _ _ => 13*rp p) (fun _ _ => by positivity) _ (entry hp hp3 hW hne) h hh
  intro t _
  apply quad_le_rowSum _ (fun _ _ => by positivity) (fun _ _ => rfl)
  intro a
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have hcardR : (Fintype.card Index:ℝ) ≤ 1170 := by exact_mod_cast hcard
  have h := mul_le_mul_of_nonneg_right hcardR (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) hr)
  apply h.trans_eq
  change 1170*(13*rp p) = 15210*rp p
  ring

end Sarkozy.RecordInduction.UpperPrime.LL10.Frame
