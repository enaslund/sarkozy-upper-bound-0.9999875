module

public import Supplement.MiddleRowMatching
public import Sarkozy.BlockAdapter.E21
public import Sarkozy.F7Repair.Law

/-! The one-coordinate law under arbitrary feasible pins in uniform sampling
without replacement. Permutations of the unused labels act transitively on
ordered pairs of distinct unused labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Sampling

open Finset Sarkozy.Peyre Sarkozy.PartVLaws Sarkozy.BlockAdapter

private theorem pair_perm {F : Type} [Fintype F] [DecidableEq F]
    (S : Finset F) {x y x' y' : F}
    (hx : x ∈ S) (hy : y ∈ S) (hd : x ≠ y)
    (hx' : x' ∈ S) (hy' : y' ∈ S) (hd' : x' ≠ y') :
    ∃ e : Equiv.Perm F, e x = x' ∧ e y = y' ∧ ∀ a ∉ S, e a = a := by
  classical
  let u : Bool → S := fun b => if b then ⟨x,hx⟩ else ⟨y,hy⟩
  let v : Bool → S := fun b => if b then ⟨x',hx'⟩ else ⟨y',hy'⟩
  have hu : Function.Injective u := by
    intro i j h
    have h' := congrArg Subtype.val h
    cases i <;> cases j <;> simp_all [u]
  have hv : Function.Injective v := by
    intro i j h
    have h' := congrArg Subtype.val h
    cases i <;> cases j <;> simp_all [v]
  obtain ⟨e,he⟩ := exists_perm_comp_eq hu hv
  let P := e.extendDomain (Equiv.refl S)
  have onS (a : S) : P (a:F) = (e a : F) :=
    Equiv.Perm.extendDomain_apply_image e (Equiv.refl S) a
  refine ⟨P,?_,?_,fun a ha => Equiv.Perm.extendDomain_apply_not_subtype _ _ ha⟩
  · exact (onS (u true)).trans (congrArg Subtype.val (congrFun he true))
  · exact (onS (u false)).trans (congrArg Subtype.val (congrFun he false))

/-- A two-coordinate law invariant under permutations of the unused labels has
the uniform off-diagonal correlation once its support avoids equal labels. -/
theorem unused_pair_corr {F : Type} [Fintype F] [DecidableEq F]
    (μ : FiniteLaw (F × F)) (S : Finset F)
    (hs : ∀ x y, μ.weight (x,y) ≠ 0 → x ∈ S ∧ y ∈ S ∧ x ≠ y)
    (hi : ∀ (e : Equiv.Perm F), (∀ a ∉ S, e a = a) →
      ∀ x y, μ.weight (e x,e y) = μ.weight (x,y)) :
    maxCorr μ Prod.fst Prod.snd ≤ 1/((S.card:ℝ)-1) := by
  obtain ⟨⟨a,b⟩,_,hp⟩ := exists_ne_zero_of_sum_ne_zero (μ.total.trans_ne one_ne_zero)
  obtain ⟨ha,hb,hab⟩ := hs a b hp
  have hc := one_lt_card.mpr ⟨a,ha,b,hb,hab⟩
  apply MiddleRow.offDiag_corr μ S (lt_of_le_of_ne (μ.nonneg _) hp.symm) (by exact_mod_cast hc)
  intro x y
  by_cases h : x ∈ S ∧ y ∈ S ∧ x ≠ y
  · obtain ⟨e,ex,ey,he⟩ := pair_perm S ha hb hab h.1 h.2.1 h.2.2
    simpa only [ite_eq_left h,ex,ey] using hi e he a b
  · rw [ite_eq_right h]
    by_contra hn
    exact h (hs x y hn)

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

/-- Uniform injective coordinates avoiding a fixed forbidden set. -/
def Good (R : Finset F) (ω : I → F) : Prop := Function.Injective ω ∧ ∀ i, ω i ∉ R
instance (R : Finset F) (ω : I → F) : Decidable (Good R ω) := by unfold Good; infer_instance

/-- Conditional correlation of a pair of coordinates under any feasible partial
pinning of the other sites. -/
theorem pinned_pair (μ : FiniteLaw (I → F)) (R : Finset F) {c : ℝ}
    (hw : ∀ ω, μ.weight ω = if Good R ω then c else 0) (i j : I) (hij : i ≠ j)
    (T : Finset I) (hi : i ∉ T) (hj : j ∉ T) (s : I → F)
    (hp : 0 < prob μ (fun ω => ∀ v ∈ T, ω v = s v)) :
    let S := (R ∪ T.image s)ᶜ
    maxCorr (condLaw μ (fun ω => ∀ v ∈ T, ω v = s v) hp) (· i) (· j) ≤
      1/((S.card:ℝ)-1) := by
  classical
  let E := fun ω : I → F => ∀ v ∈ T, ω v = s v
  let ν := condLaw μ E hp
  let S := (R ∪ T.image s)ᶜ
  let π := ν.map (fun ω => (ω i,ω j))
  have hρ : maxCorr ν (· i) (· j) = maxCorr π Prod.fst Prod.snd :=
    Cuts.maxCorr_eq_of_pairLaw _ _ _ _ _ _ (fun f => (FiniteLaw.expect_map ν (fun ω => (ω i,ω j)) (fun xy => f xy.1 xy.2)).symm)
  change maxCorr ν (· i) (· j) ≤ 1/((S.card:ℝ)-1)
  rw [hρ]
  apply unused_pair_corr
  · intro x y h
    obtain ⟨ω,hω,hxy⟩ := (map_weight_ne_zero _ _ _).mp h
    change (ω i,ω j) = (x,y) at hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
    change ind E ω * μ.weight ω / prob μ E ≠ 0 at hω
    have hE : E ω := by
      by_contra hn
      simp [ind_of_neg hn] at hω
    have hg : Good R ω := by
      by_contra hn
      simp [hw,hn] at hω
    have outside (v : I) (hv : v ∉ T) : ω v ∈ S := by
      apply mem_compl.mpr
      rw [mem_union,not_or]
      refine ⟨hg.2 v,?_⟩
      intro hmem
      obtain ⟨w,hw',he⟩ := mem_image.mp hmem
      exact hv (hg.1 ((hE w hw').trans he) ▸ hw')
    exact ⟨outside i hi,outside j hj,fun h' => hij (hg.1 h')⟩
  · intro e he x y
    have fixR (a : F) (ha : a ∈ R) := he a (notMem_compl.mpr (mem_union_left _ ha))
    have fixT (v : I) (hv : v ∈ T) := he (s v) (notMem_compl.mpr (mem_union_right _ (mem_image_of_mem _ hv)))
    have hpins (ω : I → F) : E (postcomp e ω) ↔ E ω := by
      apply forall₂_congr
      intro v hv
      change e (ω v) = s v ↔ ω v = s v
      exact (congrArg (e (ω v) = ·) (fixT v hv).symm ▸ e.apply_eq_iff_eq)
    have hgood (ω : I → F) : Good R (postcomp e ω) ↔ Good R ω := by
      have hr (a : F) : e a ∈ R ↔ a ∈ R :=
        ⟨fun h => (e.injective (fixR _ h)) ▸ h,fun h => (fixR _ h).symm ▸ h⟩
      simp only [Good,postcomp,Equiv.coe_fn_mk,Function.comp_apply,
        e.injective.of_comp_iff]
      exact and_congr Iff.rfl (forall_congr' fun v => not_congr (hr (ω v)))
    apply F7Repair.map_weight_equivariant ν (fun ω => (ω i,ω j)) (postcomp e) (e.prodCongr e)
      (fun ω => ?_) (fun _ => rfl) (x,y)
    change ind E (postcomp e ω) * μ.weight (postcomp e ω) / _ = ind E ω * μ.weight ω / _
    rw [hw,hw,if_congr (hgood ω) rfl rfl]
    by_cases h : E ω
    · rw [ind_of_pos h,ind_of_pos ((hpins ω).mpr h)]
    · rw [ind_of_neg h,ind_of_neg (fun hh => h ((hpins ω).mp hh))]

/-- Conditional pair correlations tensorize by Peyre's finite theorem. The
denominator 20 covers all fixed labels and all additional pins in an upper
matching row, including both layers. -/
theorem disjoint_rows (μ : FiniteLaw (I → F)) (R : Finset F) {c : ℝ}
    (hw : ∀ ω, μ.weight ω = if Good R ω then c else 0)
    (hsize : R.card + Fintype.card I + 1 ≤ 20) (hF : 21 ≤ Fintype.card F)
    (A B : Finset I) (hAB : Disjoint A B) (hk : A.card = B.card) :
    maxCorr μ (fun ω (v : A) => ω v) (fun ω (v : B) => ω v) ≤
      (A.card:ℝ) / ((Fintype.card F:ℝ)-20) := by
  classical
  let e := 1 / ((Fintype.card F:ℝ)-20)
  have hn : (20:ℝ) < Fintype.card F := by exact_mod_cast hF
  have he : 0 ≤ e := div_nonneg zero_le_one (by linarith)
  let eval := fun (v : I) (ω : I → F) => ω v
  have h := peyre_finite μ eval A B hAB (fun _ _ => e) (fun _ _ _ _ => he)
    (Λ := (A.card:ℝ)*e) (mul_nonneg (Nat.cast_nonneg _) he) (fun x => ?_) (fun i hi j hj T _ hit hjt s hp => ?_)
  · exact (h.trans (min_le_right _ _)).trans_eq (by dsimp only [e]; ring)
  · simp only [← Finset.mul_sum,Finset.sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    have hc := sq_sum_le_card_mul_sum_sq (s := (univ : Finset B)) (f := x)
    rw [card_univ,Fintype.card_coe,← hk] at hc
    have hbound := mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg A.card) (sq_nonneg e))
    nlinarith only [hbound]
  · have hij : i ≠ j := fun heq => disjoint_left.mp hAB hi (heq ▸ hj)
    have hh := pinned_pair μ R hw i j hij T hit hjt s hp
    refine hh.trans (one_div_le_one_div_of_le (by linarith : (0:ℝ)<(Fintype.card F:ℝ)-20) ?_)
    have hbad : (R ∪ T.image s).card + 1 ≤ 20 := by
      have h₁ := card_union_le R (T.image s)
      have h₂ : (T.image s).card ≤ T.card := card_image_le
      have h₃ : T.card ≤ Fintype.card I := card_le_univ T
      omega
    rw [card_compl]
    have hc : (R ∪ T.image s).card ≤ Fintype.card F := card_le_univ _
    rw [Nat.cast_sub hc]
    have hh' : ((R ∪ T.image s).card:ℝ)+1 ≤ 20 := by exact_mod_cast hbad
    linarith

end Sarkozy.RecordInduction.UpperPrime.Sampling
