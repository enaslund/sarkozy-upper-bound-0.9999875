module

public import Supplement.SelectedUpperRootHistoricalDegreeData

/-! The physical LL22 degree-one cut and norm errors on the three early bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
open Finset HistoricalGrid Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.Labellings Sarkozy.Extraction
open Coincidence.Ordered

variable (i : I) {p : ℕ} [Fact p.Prime] (hp : HistoricalGrid.floor (stage i)≤p)
  (W : Target.Weil) (hne : (injLabellings (ZMod p) Root.LL22.G).Nonempty)

omit [Fact p.Prime] in
include hp in
private theorem small (d : ℕ) (hd : d≤20) : smallConst p d 72 ≤ (delta i:ℝ) := by
  obtain ⟨_,hlt,hd0,_⟩ := checked i
  have hd0' := (Rat.cast_nonneg (K:=ℝ)).mpr hd0
  have hlt' := (Rat.cast_lt (K:=ℝ)).mpr hlt
  push_cast at hlt'
  have he {a t : ℕ} (ha : a≤t) : TraceMixing.coarseErr p a 72 ≤ (Low.err (q i) t 72:ℝ) := by
    rw [←coarseError_eq_coarseErr (Nat.cast_nonneg p)]
    exact (coarseError_mono (by norm_num) ha).trans (Low.err_bound (q i) (rate i hp) t 72)
  have e0 := he hd
  have e1 := he (show d+1≤21 by omega)
  unfold smallConst
  apply (div_le_iff₀ (sub_pos.mpr (e0.trans_lt hlt'))).mpr
  calc _ ≤ (Low.err (q i) 20 72:ℝ)+(Low.err (q i) 21 72:ℝ) := add_le_add e0 e1
       _ = (delta i:ℝ)*(1-(Low.err (q i) 20 72:ℝ)) := by
         unfold delta
         push_cast
         field_simp [(sub_pos.mpr hlt').ne']
       _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left e0 1) hd0'

omit [Fact p.Prime] in
include hp in
private theorem denominators : 1/((p:ℝ)-1) ≤ 1/10^12 ∧ (p:ℝ)/((p:ℝ)-1) ≤ 100001/100000 ∧
    1/(((p:ℝ)-1)*rp p)=((p:ℝ)/((p:ℝ)-1))*rp p := by
  have h52 := (floor52 (stage i)).trans hp
  have h : (2:ℝ)^52≤p := by exact_mod_cast h52
  have hd : 0<(p:ℝ)-1 := by linarith
  have hr : 0<rp p := by unfold rp; positivity
  refine ⟨(div_le_div_iff₀ hd (by norm_num)).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith),?_⟩
  have hp0 : (p:ℝ)≠0 := by linarith
  have hg : (p:ℝ)*rp p^2 =1 := by rw [rp_sq,mul_inv_cancel₀ hp0]
  field_simp [hd.ne',hr.ne']
  nlinarith only [hg]

include hp W in
theorem error (ξ : ZMod p) : NormLe (errQ (cutLaw (Root.LL22.halfLaw hne).weight (cutKn Root.LL22 hne))
    (sgnZ (p:=p) Root.LL22) ξ) (eta i:ℝ) := by
  have h52 := (floor52 (stage i)).trans hp
  have hs := Root.coarseErr_root_lt_nat h52
  have hw := weilBound_of_target W p (by omega)
  have hrow (k : Root.LL22.cut.Half) : ∑ l,(if sgnZ (p:=p) Root.LL22 k l=0 then mXcut p Root.LL22 k l else 0) ≤
      36*(delta i:ℝ) := by
    calc _ ≤ ∑ _ : Root.LL22.cut.Half,(delta i:ℝ) := sum_le_sum fun l _ => by
          unfold mXcut
          split_ifs
          · apply (min_le_left ..).trans
            unfold deltaXConst
            rw [card_slot]
            exact small i hp _ (nbrCount_G_le Root.LL22 Root.LL22_hdeg _)
          · exact (Rat.cast_nonneg (K:=ℝ)).mpr (checked i).2.2.1
         _ = _ := by simp only [sum_const,card_univ,Root.LL22_card_half,nsmul_eq_mul,Nat.cast_ofNat]
  apply normLe_mono (errQ_cut Root.LL22 (by omega) hne Root.LL22_deltaE (by norm_num) _
    (mXcut_nonneg Root.LL22 card_slot.le Root.LL22_hdeg hs) (mXcut_symm Root.LL22)
    (hsmall_cut Root.LL22 card_slot.le Root.LL22_hdeg hs hw hne) hrow ξ)
  obtain ⟨hu,ht,he⟩ := denominators i hp
  obtain ⟨_,_,hd,ha,_⟩ := checked i
  have ha' := (Rat.cast_le (K:=ℝ)).mpr ha
  push_cast at ha'
  have hd' := (Rat.cast_nonneg (K:=ℝ)).mpr hd
  rw [Root.LL22_card_half,Nat.cast_ofNat,show (10:ℝ)/((p:ℝ)-1)=10*(1/((p:ℝ)-1)) by ring,
    show (36:ℝ)/(((p:ℝ)-1)*rp p)=36*(1/(((p:ℝ)-1)*rp p)) by ring,he]
  have hr : 0≤rp p := by unfold rp; positivity
  have hq := rate i hp
  apply le_trans _ ha'
  calc _ ≤ 10*(1/10^12) + (100001/100000)*(36*(delta i:ℝ)) +36*((100001/100000)*(q i:ℝ)) := by
           gcongr
       _ = _ := by ring

include hp in
theorem norm_error (ξ : ZMod p) : NormLe (fun k l => degoneN (Root.LL22.halfLaw hne).weight ξ k l -
    if k=l then 1 else 0) (1/10^6) := by
  have h52 := (floor52 (stage i)).trans hp
  have hrow (k : Root.LL22.cut.Half) : ∑ l,(if k=l then (0:ℝ) else 1) ≤ 36 := by
    calc _ ≤ ∑ _ : Root.LL22.cut.Half,(1:ℝ) := sum_le_sum fun _ _ => by split_ifs <;> norm_num
         _ = _ := by simp only [sum_const,card_univ,Root.LL22_card_half,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  apply normLe_mono (degoneN_cut Root.LL22 (by omega) hne (fun _ _=>1) (fun _ _=>zero_le_one) (fun _ _=>rfl)
    (fun k l _=>norm_deltaMu_le_one Root.LL22 _ (Root.LL22.halfLaw hne).nonneg (Root.LL22.halfLaw hne).total k l) hrow ξ)
  obtain ⟨hu,ht,_⟩ := denominators i hp
  obtain ⟨_,_,_,_,ha,_⟩ := checked i
  have ha' := (Rat.cast_le (K:=ℝ)).mpr ha
  push_cast at ha'
  have hr : 0≤rp p := by unfold rp; positivity
  have hq := rate i hp
  rw [Root.LL22_card_half,Nat.cast_ofNat,show ((36:ℝ)-1)/((p:ℝ)-1)=35*(1/((p:ℝ)-1)) by ring]
  apply le_trans _ ha'
  calc _ ≤ 35*(1/10^12)+(100001/100000)*(q i:ℝ)*36 := by gcongr
       _ = _ := by ring

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
