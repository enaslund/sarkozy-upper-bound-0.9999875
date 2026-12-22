module

public import Supplement.SelectedUpperRootHistoricalDegreeComparison
public import Supplement.SelectedUpperRootHistoricalDegreePerp
public import Sarkozy.Spectral.Variance

/-! The local normalized variance of the actual LL22 completion counts and
its contribution to the diagonal error of the unweighted star product. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
open Finset Coincidence.Ordered HistoricalGrid Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.Labellings
open Sarkozy.InfluenceGlue

set_option maxRecDepth 20000

variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev allowed (j : Site .layer) (x : Site .layer→ZMod p) := allowedSet Root.LL22.Nset (sgnZ Root.LL22) j x
noncomputable def completions (j : Site .layer) (x : Site .layer→ZMod p) (a : ZMod p) : ℝ := NcountAt Root.LL22 x j a
noncomputable def average (j : Site .layer) (x : Site .layer→ZMod p) : ℝ :=
  (∑ a ∈ allowed j x,completions j x a)/(allowed j x).card
noncomputable def relativeVariance (j : Site .layer) (x : Site .layer→ZMod p) : ℝ :=
  (∑ a ∈ allowed j x,(completions j x a/average j x-1)^2)/(allowed j x).card

def localPrice : I→ℚ | .s53 => 1/125 | .s54 => 1/360 | .s55 => 1/850

def diagonalPrice (i : I) : ℚ := 36*1024^2/(2^52)+1024/(1-1/10000)*(localPrice i+(1/10000)^2)

set_option maxRecDepth 20000 in
theorem local_checks (i : I) : Low.err (q i) 10 36 ≤ 1/10000 ∧ 0≤diagonalPrice i ∧
    (HistoricalGrid.mixed .layer (stage i)*q i)^2 ≤ 1/10^10 ∧
    36*((6/5)*(5/4)*diagonalPrice i+6*1024^2/10^10) ≤ variancePrice i := by cases i <;> decide +kernel

noncomputable abbrev cond (hn : (injLabellings (ZMod p) Root.LL22.G).Nonempty) := condP (Root.LL22.halfLaw hn).weight (cutKn Root.LL22 hn)
noncomputable abbrev row (hn : (injLabellings (ZMod p) Root.LL22.G).Nonempty) := rhoK (Root.LL22.halfLaw hn).weight (cutKn Root.LL22 hn)

theorem model_product (j : Site .layer) (x : Site .layer→ZMod p) (a : ZMod p) :
    (DegreeModel.density .layer j x a:ℂ)=starProd Root.LL22.Nset (sgnZ Root.LL22) j x a := by
  unfold DegreeModel.density starProd
  push_cast
  apply prod_congr rfl
  intro v _
  have hχ (z : ZMod p) : ((chiRe z:ℝ):ℂ)=Characters.chiC p z := by unfold chiRe; rw [chiC_apply,Complex.ofReal_intCast]
  rw [map_mul,←hχ,←hχ]
  rfl

theorem model_abs (j : Site .layer) (x : Site .layer→ZMod p) (a : ZMod p) : |DegreeModel.density .layer j x a|≤1024 := by
  have h := norm_starProd_le Root.LL22.Nset (sgnZ Root.LL22) j x a
  rw [←model_product,Complex.norm_real,Real.norm_eq_abs,show (Root.LL22.Nset j).card=10 from Root.LL22_r_exact j] at h
  exact h.trans_eq (by norm_num)

private theorem allowed_disjoint {J : Type*} [Fintype J] [DecidableEq J] (N : J→Finset J) (σ : J→J→ZMod p) (j : J) (x : J→ZMod p) :
    Disjoint (allowedSet N σ j x) (univ.image x) := by
  apply disjoint_left.mpr
  intro a ha
  simp only [allowedSet,mem_filter,mem_univ,true_and] at ha
  exact ha.1

private theorem model_off (j : Site .layer) (x : Site .layer→ZMod p) {a : ZMod p} (ha : a∉univ.image x) :
    DegreeModel.density .layer j x a = if a∈allowed j x then 1024 else 0 := by
  have h := starProd_off_labels Root.LL22.Nset (sgnZ Root.LL22) (fun _ _ hj => sgnZ_ne_zero Root.LL22 hj) j x ha
  rw [←model_product,show (Root.LL22.Nset j).card=10 from Root.LL22_r_exact j] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

private theorem average_eq (j : Site .layer) (x : Site .layer→ZMod p) :
    average j x=(Root.LL22.Ncount x:ℝ)/(allowed j x).card := by
  unfold average completions
  congr 1
  norm_cast
  rw [Ncount_eq_sum Root.LL22 x j]
  exact sum_subset (subset_univ _) fun a _ ha=>NcountAt_off Root.LL22 x j ha

set_option maxHeartbeats 1200000 in
include p in
theorem local_diagonal (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (hw : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) Root.LL22.G).Nonempty) (j : Site .layer) (x : Site .layer→ZMod p)
    (hx : x∈injLabellings (ZMod p) Root.LL22.halfGraph) (hN : Root.LL22.Ncount x≠0)
    (hv : relativeVariance j x ≤ (localPrice i:ℝ)) :
    (∑ a,((p:ℝ)*cond hn j x a-DegreeModel.density .layer j x a)^2)/(p:ℝ) ≤ (diagonalPrice i:ℝ) := by
  let S := allowed j x
  let X := univ.image x
  have hd : Disjoint S X := allowed_disjoint Root.LL22.Nset (sgnZ Root.LL22) j x
  have hp52 := (floor52 (stage i)).trans hp
  have hpR : (2:ℝ)^52≤p := by exact_mod_cast hp52
  have hp0 : (0:ℝ)<p := by positivity
  have he : TraceMixing.coarseErr p 10 36 ≤ 1/10000 := by
    rw [←coarseError_eq_coarseErr (Nat.cast_nonneg p)]
    apply (Low.err_bound (q i) (rate i hp) 10 36).trans
    have h := (Rat.cast_le (K:=ℝ)).mpr (local_checks i).1
    push_cast at h
    exact h
  obtain ⟨hl,hu⟩ := allowedSet_coarse Root.LL22 hw hx j
  rw [show (Root.LL22.Nset j).card=10 from Root.LL22_r_exact j,Root.LL22_card_half] at hl hu
  norm_num only [Nat.cast_ofNat] at hl hu
  change (p:ℝ)/1024*(1-TraceMixing.coarseErr p 10 36)≤(S.card:ℝ) at hl
  change (S.card:ℝ)≤(p:ℝ)/1024*(1+TraceMixing.coarseErr p 10 36) at hu
  have hlo : (p:ℝ)*(1-1/10000)≤1024*S.card := by nlinarith only [hl,mul_le_mul_of_nonneg_left he hp0.le]
  have hup : 1024*(S.card:ℝ)≤(p:ℝ)*(1+1/10000) := by nlinarith only [hu,mul_le_mul_of_nonneg_left he hp0.le]
  have hc : 0<(S.card:ℝ) := by linarith
  have hc' : S.Nonempty := card_pos.mp (by exact_mod_cast hc)
  have hC : average j x≠0 := by rw [average_eq]; exact div_ne_zero (by exact_mod_cast hN) hc.ne'
  have prob (a : ZMod p) : cond hn j x a=completions j x a/(Root.LL22.Ncount x:ℝ) :=
    condP_eq_count Root.LL22 hn x j a
  have hOn (a : ZMod p) (ha : a∈S) : (p:ℝ)*cond hn j x a-DegreeModel.density .layer j x a=
      ((S.card:ℝ)/p)⁻¹*(completions j x a/average j x-1)+(((S.card:ℝ)/p)⁻¹-1024) := by
    rw [model_off j x (fun h=>disjoint_left.mp hd ha h),ite_eq_left ha,prob a,average_eq]
    unfold completions
    change _= ((S.card:ℝ)/p)⁻¹*(_/(_/S.card)-1)+(((S.card:ℝ)/p)⁻¹-1024)
    field_simp [hc.ne',hp0.ne',show (Root.LL22.Ncount x:ℝ)≠0 by exact_mod_cast hN]
    ring
  have hOut (a : ZMod p) (ha : a∉S) : cond hn j x a=0 := by rw [prob a,completions,NcountAt_off Root.LL22 x j ha,Nat.cast_zero,zero_div]
  have hpr := Spectral.projection_diagonal S X hd hc' (completions j x) (fun a=>(p:ℝ)*cond hn j x a-DegreeModel.density .layer j x a)
    (α:=(S.card:ℝ)/p) (Cbar:=average j x) (κ:=1024) (ehat:=1/10000) (vbar:=(localPrice i:ℝ)) (n:=36)
    (by rw [ZMod.card]) rfl hC (by exact card_image_le.trans_eq (show univ.card=36 from (card_univ.trans Root.LL22_card_half)))
    hOn (fun a ha=>by rw [hOut a (fun h=>disjoint_left.mp hd h ha),mul_zero,zero_sub,abs_neg]; exact model_abs j x a)
    (fun a ha hx'=>by rw [hOut a ha,mul_zero,model_off j x hx',ite_eq_right ha,sub_zero]) hv
    (by rw [inv_div,div_le_div_iff₀ hc (by norm_num)]; exact hlo)
    (by rw [abs_le]; constructor <;> field_simp [hp0.ne'] <;> linarith) (by norm_num) (by norm_num)
  rw [ZMod.card] at hpr
  apply hpr.trans
  unfold diagonalPrice
  push_cast
  gcongr

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
