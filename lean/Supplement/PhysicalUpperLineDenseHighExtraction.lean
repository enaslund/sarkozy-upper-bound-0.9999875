module

public import Sarkozy.SpectralD.SmallNonstar

/-! For an induced chart with at most eighteen vertices and maximum degree
four, one edge costs at most 2^11/√p. Two matched edges cost at most 2^16/p.
Both estimates hold for primes at least 2^128. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.WeakExtraction
open Finset Sarkozy.SpectralD Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings
variable {p : ℕ} {U : Type*} [Fintype U] [DecidableEq U]

private theorem root_bound (hp : 2^128≤p) : (Real.sqrt p)⁻¹ ≤ (2:ℝ)⁻¹^64 := by
  have h := Real.sqrt_le_sqrt (show (2:ℝ)^128 ≤ p by exact_mod_cast hp)
  rw [show 128=64*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)] at h
  simpa only [inv_pow] using inv_anti₀ (by positivity : (0:ℝ)<2^64) h

private theorem count_error (G : OrientedGraph U) (hn : Fintype.card U≤18) (hp : 2^128≤p) (i : U) :
    coarseError (rowsDeg0 G i) p 18 ≤ 1/100 := by
  have hq : (2:ℝ)^128 ≤ p := by exact_mod_cast hp
  calc _ ≤ coarseError 18 p 18 := coarseError_mono (by positivity) (small_rowsDeg G hn i)
       _ ≤ coarseError 18 ((2:ℝ)^128) 18 := collision_coarseError_anti _ (by norm_num) (by positivity) hq
       _ ≤ _ := by
         unfold coarseError
         rw [show 128=64*2 by rfl,pow_mul,Real.sqrt_sq (by positivity)]
         norm_num [coarseH]

private theorem rowsR_bound (G : OrientedGraph U) (hn : Fintype.card U ≤ 18)
    (hp : 2 ^ 128 ≤ p) : rowsR G p 18 univ ≤ 2 := by
  have he := count_error G hn hp
  calc rowsR G p 18 univ ≤ ∏ _i : U, (101/99 : ℝ) := by
          simp only [rowsR, Nat.cast_ofNat]
          apply prod_le_prod₀
          · intro i _
            exact div_nonneg (by linarith [coarseError_nonneg (q := (p : ℝ)) (n := 18) (by norm_num) (rowsDeg0 G i)])
              (by linarith only [he i])
          · intro i _
            apply (div_le_iff₀ (by linarith only [he i])).mpr
            linarith only [he i]
    _ = (101/99 : ℝ) ^ Fintype.card U := by rw [prod_const,card_univ]
    _ ≤ (101/99 : ℝ)^18 := pow_le_pow_right₀ (by norm_num) hn
    _ ≤ _ := by norm_num

private theorem count_product_lower (G : OrientedGraph U) (hn : Fintype.card U≤18)
    (hp : 2^128≤p) : (99/100:ℝ)^18 ≤ ∏ i : U, (1-coarseError (rowsDeg0 G i) p 18) := by
  calc _ ≤ (99/100:ℝ)^Fintype.card U := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
       _ = ∏ _i : U,(99/100:ℝ) := by rw [prod_const,card_univ]
       _ ≤ _ := prod_le_prod₀ (fun _ _=>by norm_num) (fun i _=>by linarith only [count_error G hn hp i])

private theorem Jsp_bound (G : OrientedGraph U) (ς : U → U → ℤ)
    (hn : Fintype.card U ≤ 18) (hp : 2 ^ 128 ≤ p) :
    Real.exp ((Real.sqrt p)⁻¹ ^ 2 * cmpJsp G ς) ≤ 4 := by
  have hr := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (root_bound hp) 2
  have hj := mul_le_mul_of_nonneg_left (small_cmpJsp G ς hn)
    (sq_nonneg ((Real.sqrt p)⁻¹))
  have ha : (Real.sqrt p)⁻¹ ^ 2 * cmpJsp G ς ≤ 1 := by
    calc _ ≤ (Real.sqrt p)⁻¹ ^ 2 * 2 ^ 82 := hj
      _ ≤ ((2 : ℝ)⁻¹ ^ 64) ^ 2 * 2 ^ 82 :=
          mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ _ := by norm_num
  exact (Real.exp_le_exp.mpr ha).trans (Real.exp_one_lt_three.le.trans (by norm_num))

private theorem lambda_bound (G : OrientedGraph U) (ς : U → U → ℤ)
    (hn : Fintype.card U ≤ 18) (hp : 2 ^ 128 ≤ p) :
    cmpLambda0 G ς p 18 (1 / 100) 2 ≤ 2 ^ 5 := by
  have he : ∀ i, coarseError (rowsDeg0 G i) p 18 < 1 :=
    fun i => (count_error G hn hp i).trans_lt (by norm_num)
  have hR0 : 0 ≤ rowsR G p 18 univ := zero_le_one.trans (rowsR_univ_ge_one G he)
  have hR := pow_le_pow_left₀ hR0 (rowsR_bound G hn hp) 2
  have hprod := count_product_lower G hn hp
  have hden : (1/2:ℝ) ≤ (1-1/100)^2*∏ i : U,(1-coarseError (rowsDeg0 G i) p 18) := by
    calc (1/2:ℝ) ≤ (1-1/100)^2*(99/100)^18 := by norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
  unfold cmpLambda0
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).mpr
  calc _ ≤ (2:ℝ)^2*4 := mul_le_mul hR (Jsp_bound G ς hn hp) (Real.exp_pos _).le (by norm_num)
       _ = 2^5*(1/2:ℝ) := by norm_num
       _ ≤ _ := mul_le_mul_of_nonneg_left hden (by norm_num)

private theorem occupancy_bound (G : OrientedGraph U) (hn : Fintype.card U ≤ 18)
    (hp : 2 ^ 128 ≤ p) (V W : Finset U) :
    Real.exp (cmpGamma p 18 36 * cmpOc G ∅ V W (univ \ V) (univ \ W)) ≤ 4 := by
  have hr0 : 0 ≤ (Real.sqrt p)⁻¹ := by positivity
  have hr := root_bound hp
  have hr1 : (Real.sqrt p)⁻¹ ≤ 1 := hr.trans (by norm_num)
  have hr2 : (Real.sqrt p)⁻¹ ^ 2 ≤ (Real.sqrt p)⁻¹ := by nlinarith
  have hg0 : 0 ≤ cmpGamma p 18 36 := by unfold cmpGamma; positivity
  have hg : cmpGamma p 18 36 ≤ 27 * (Real.sqrt p)⁻¹ := by
    unfold cmpGamma
    norm_num only [Nat.cast_ofNat]
    linarith
  have ha : cmpGamma p 18 36 * cmpOc G ∅ V W (univ \ V) (univ \ W) ≤ 1 := by
    calc _ ≤ cmpGamma p 18 36 * 2 ^ 25 :=
            mul_le_mul_of_nonneg_left (small_cmpOc_empty G hn V W) hg0
      _ ≤ (27 * (Real.sqrt p)⁻¹) * 2 ^ 25 :=
            mul_le_mul_of_nonneg_right hg (by positivity)
      _ ≤ (27 * ((2 : ℝ)⁻¹ ^ 64)) * 2 ^ 25 := by gcongr
      _ ≤ _ := by norm_num
  exact (Real.exp_le_exp.mpr ha).trans (Real.exp_one_lt_three.le.trans (by norm_num))


private theorem degree_edges (G : OrientedGraph U) (d : ∀ i,rowsDeg0 G i≤4)
    (V C : Finset U) (hVC : ∀ v∈V,v∉C) : edgesIn G V+edgesBetween G V C≤V.card*4 := by
  obtain ⟨ord,hi,h0,_,h2,_⟩ := cmp_exists_order G V C hVC (fun _=>0)
  rw [←cmp_sum_ordT G V C ord hi hVC (fun a ha v hv=>h0 a ha v (hVC v hv)) h2]
  calc _ ≤ ∑ _v∈V,4 := sum_le_sum fun v _=>(ordT_le_deg G ord v).trans (d v)
       _ = _ := by simp only [sum_const,smul_eq_mul]

private theorem active_edges {k : ℕ} (G : OrientedGraph U) (d : ∀ i,rowsDeg0 G i≤4)
    {S : Finset (U×U)} {w : Fin k → U×U} (hw : IsWitness S S ∅ w) :
    cmpEx G ∅ (witV w) (witW w) (univ \ witV w) (univ \ witW w)≤k*4+k*4 := by
  have x := degree_edges G d (witV w) (univ \ witV w) (fun v hv h=>(mem_sdiff.mp h).2 hv)
  have z := degree_edges G d (witW w) (univ \ witW w) (fun v hv h=>(mem_sdiff.mp h).2 hv)
  rw [witness_card_fst hw] at x
  rw [witness_card_snd hw] at z
  simpa only [cmpEx,filter_empty,card_empty,zero_add] using add_le_add x z

variable [Fact p.Prime]

theorem monomial (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : 2 ^ 128 ≤ p) (G : OrientedGraph U) (ς : U → U → ℤ)
    (hς : ∀ j k, ς j k = 0 ∨ ς j k = 1 ∨ ς j k = -1)
    (hanti : ∀ j k, ς k j = -ς j k) (d : ∀ i,rowsDeg0 G i≤4) (hn : Fintype.card U ≤ 18)
    (hne : (injLabellings (ZMod p) G).Nonempty) (S : Finset (U × U))
    (hS : IsNonstar S) (hsign : ∀ e ∈ S, ς e.1 e.2 ≠ 0)
    (f h : (U → ZMod p) → ℝ) :
    |(graphLaw G hne).expect (fun x => f x * (graphLaw G hne).expect (fun x' =>
        (∏ e ∈ S, chiPair ς e x x') * h x'))| ≤
      2 ^ 16 * (Real.sqrt p)⁻¹ ^ 2 *
        Real.sqrt ((graphLaw G hne).expect (fun x => f x ^ 2)) *
        Real.sqrt ((graphLaw G hne).expect (fun x => h x ^ 2)) := by
  obtain ⟨w, hw⟩ := singleton_witness hS
  have hb := extraction_compressed_class_two (by omega) h4 hW G ς hς hanti hne hn
    (ehat := 1 / 100)
    (fun i => by simpa only [ZMod.card, Nat.cast_ofNat] using count_error G hn hp i)
    (by norm_num) (small_cmpDeg G ς hn) S S ∅ hsign
    ⟨le_rfl, empty_subset _, by simp⟩ w hw
    (univ \ witV w) (univ \ witW w) (singleton_cover S w) f h
  simp only [cls_singleton, sum_singleton, union_empty, sdiff_self, bot_eq_empty,
    ZMod.card] at hb
  have hk : (2 : ℝ) ^ twoCycleCount (witnessIdx S w) ≤ 2 := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (cmp_twoCycleCount_le_one (witnessIdx S w))
  have hs : Real.sqrt ((2 : ℝ) ^ cmpEx G ∅ (witV w) (witW w)
      (univ \ witV w) (univ \ witW w)) ≤ 2 ^ 8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc _ ≤ (2 : ℝ) ^ 16 := pow_le_pow_right₀ (by norm_num) (active_edges G d hw)
      _ = _ := by norm_num
  have hL0 : 0 ≤ cmpLambda0 G ς p 18 (1 / 100) 2 := by
    unfold cmpLambda0
    apply div_nonneg (by positivity)
    apply mul_nonneg (by norm_num)
    exact prod_nonneg fun i _ => by
      norm_num only [Nat.cast_ofNat]
      linarith [count_error G hn hp i]
  have h1 := mul_le_mul hk hs (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul h1 (lambda_bound G ς hn hp) hL0 (by positivity)
  have h3 := mul_le_mul h2 (occupancy_bound G hn hp (witV w) (witW w))
    (Real.exp_pos _).le (by positivity)
  have hc := mul_le_mul_of_nonneg_left h3 (sq_nonneg ((Real.sqrt p)⁻¹))
  have hcoef :
      2 ^ twoCycleCount (witnessIdx S w) * (Real.sqrt p)⁻¹ ^ 2 *
        Real.sqrt ((2 : ℝ) ^ cmpEx G ∅ (witV w) (witW w)
          (univ \ witV w) (univ \ witW w)) *
        cmpLambda0 G ς p 18 (1 / 100) 2 *
        Real.exp (cmpGamma p 18 36 * cmpOc G ∅ (witV w) (witW w)
          (univ \ witV w) (univ \ witW w)) ≤ 2 ^ 16 * (Real.sqrt p)⁻¹ ^ 2 := by
    nlinarith [sq_nonneg ((Real.sqrt p)⁻¹)]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- A single occupied edge suffices for an O(p⁻¹ᐟ²) bound on any nonempty
monomial. This deliberately coarse bound controls normalization and repair. -/
theorem monomial_one (hW : WeilBound (ZMod p)) (hp : 2^128≤p) (G : OrientedGraph U)
    (ς : U → U → ℤ) (hς : ∀ i j,ς i j=0 ∨ ς i j=1 ∨ ς i j= -1) (anti : ∀ i j,ς j i= -ς i j) (d : ∀ i,rowsDeg0 G i≤4)
    (hn : Fintype.card U ≤18) (hne : (injLabellings (ZMod p) G).Nonempty) (S : Finset (U × U))
    (nonempty : S.Nonempty) (sign : ∀ e∈S,ς e.1 e.2≠0) (f g : (U → ZMod p) → ℝ) :
    let μ := graphLaw G hne
    |μ.expect (fun x => f x*μ.expect (fun y => (∏ e∈S,chiPair ς e x y)*g y))| ≤
      (2:ℝ)^11*(Real.sqrt p)⁻¹*Real.sqrt (μ.expect (f · ^2))*Real.sqrt (μ.expect (g · ^2)) := by
  obtain ⟨e,he⟩ := nonempty
  let w := fun _ : Fin 1 => e
  have hw : IsWitness S S ∅ w := ⟨fun _ => he,fun _ _ _ => Subsingleton.elim ..,
      fun _ _ _ => Subsingleton.elim ..,fun _ ha _ _ => Or.inl ha⟩
  have ac : IsAcyclicWitness (witnessIdx S w) := by
    intro i h
    cases h with
    | single h => exact h.2 (Subsingleton.elim ..)
    | tail _ h => exact h.2 (Subsingleton.elim ..)
  have ker := Sarkozy.ExtractionK.IsWitness.rectKer_opBound_acyclic (p:=p) hw (by omega) ς (fun e he => (hς e.1 e.2).resolve_left (sign e he)) ac
  have ker' : Sarkozy.Influence.OpBound (injTuples (ZMod p) (witV w)) (injTuples (ZMod p) (witW w))
      (rectKer ς S (witV w) (witW w)) (1*Real.sqrt (Fintype.card (ZMod p))^(1:ℕ)) := by
    simpa only [ZMod.card,one_mul,witV,witW] using ker
  have all := extraction_compressed_class hW G ς hς anti hne hn (ehat:=1/100)
    (fun i => by simpa only [ZMod.card,Nat.cast_ofNat] using count_error G hn hp i)
    (by norm_num) (small_cmpDeg G ς hn) S S ∅ sign ⟨le_rfl,empty_subset _,by simp⟩ w hw
    (univ \ witV w) (univ \ witW w) (singleton_cover S w) (by norm_num) ker' f g
  simp only [cls_singleton,sum_singleton,union_empty,sdiff_self,bot_eq_empty,ZMod.card,pow_one,one_mul] at all
  have ex := active_edges G d hw
  have sz : Real.sqrt ((2:ℝ)^cmpEx G ∅ (witV w) (witW w) (univ \ witV w) (univ \ witW w)) ≤ 2^4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,(pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ex).trans (by norm_num)⟩
  have P : 0 < ∏ i : U,(1-coarseError (rowsDeg0 G i) p 18) := prod_pos fun i _ => by linarith only [count_error G hn hp i]
  have A : 0≤rowsR G p 18 univ ^2*Real.exp ((Real.sqrt p)⁻¹^2*cmpJsp G ς) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have lc : cmpLambda0 G ς p 18 (1/100) 1 ≤ cmpLambda0 G ς p 18 (1/100) 2 := by
    apply div_le_div_of_nonneg_left A (mul_pos (by norm_num) P) (mul_le_mul_of_nonneg_right (by norm_num) P.le)
  have l0 : 0 ≤ cmpLambda0 G ς p 18 (1/100) 1 := div_nonneg A (mul_nonneg (by norm_num) P.le)
  have bounds := mul_le_mul (mul_le_mul sz (lc.trans (lambda_bound G ς hn hp)) l0 (by positivity))
    (occupancy_bound G hn hp (witV w) (witW w)) (Real.exp_pos ..).le (by positivity)
  have r0 : 0≤(Real.sqrt p)⁻¹ := by positivity
  have p1 := mul_le_mul_of_nonneg_left bounds r0
  have cc : (Real.sqrt p)⁻¹*Real.sqrt ((2:ℝ)^cmpEx G ∅ (witV w) (witW w) (univ \ witV w) (univ \ witW w))*
      cmpLambda0 G ς p 18 (1/100) 1*Real.exp (cmpGamma p 18 36*cmpOc G ∅ (witV w) (witW w) (univ \ witV w) (univ \ witW w)) ≤
      2^11*(Real.sqrt p)⁻¹ := by nlinarith only [p1,r0]
  exact all.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.WeakExtraction
