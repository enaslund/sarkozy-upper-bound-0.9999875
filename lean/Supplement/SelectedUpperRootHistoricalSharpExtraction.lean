module

public import Sarkozy.ExtractionK.GradedPartitionLogConvex

/-! The graded grouped extraction estimate already prices its cover densities
inside the record factor. Keep this sharper estimate when transporting the
historical coefficients to a row of the paper. -/
@[expose] public section
namespace Sarkozy.ExtractionK.SharpHistorical
open Finset Sarkozy.Labellings Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime] {U : Type*} [Fintype U] [DecidableEq U]

theorem leaf (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2)
    (h4 : FourCycleBound p)
    (G : OrientedGraph U) (ς : U → U → ℤ)
    (hς : ∀ j k, ς j k = 0 ∨ ς j k = 1 ∨ ς j k = -1) (hanti : ∀ j k, ς k j = -ς j k)
    (hne : (injLabellings (ZMod p) G).Nonempty) {n : ℕ} (hn : Fintype.card U ≤ n) {ehat : ℝ}
    (hehat : ∀ i, grGraded p (rowsDeg0 G i) n ≤ ehat) (hehat1 : ehat < 1)
    (Ex P A : Finset (U × U)) (hEx : ∀ e ∈ Ex, ς e.1 e.2 ≠ 0) (hcls : IsClassDatum Ex (P, A))
    {k : ℕ} (w : Fin k → U × U) (hw : IsWitness Ex P A w)
    (hcard : ∀ i, (twoCycleComponent (witnessIdx P w) i).card ≤ 2)
    (Cx Cz : Finset U) (hcov : IsCover Ex P A w Cx Cz) (ordX ordZ : U → ℕ)
    (hordX : Function.Injective ordX) (hordZ : Function.Injective ordZ)
    (hX0 : ∀ a ∈ Cx, ∀ b, b ∉ Cx → ordX a < ordX b)
    (hZ0 : ∀ a ∈ Cz, ∀ b, b ∉ Cz → ordZ a < ordZ b)
    (hX1 : ∀ a, a ∉ univ \ (witV w ∪ Cx) → ∀ b ∈ univ \ (witV w ∪ Cx), ordX a < ordX b)
    (hZ1 : ∀ a, a ∉ univ \ (witW w ∪ Cz) → ∀ b ∈ univ \ (witW w ∪ Cz), ordZ a < ordZ b)
    (f h : (U → ZMod p) → ℝ) :
    |(graphLaw G hne).expect (fun x => f x * (graphLaw G hne).expect (fun x' =>
        (∑ S ∈ cls Ex P A, ∏ e ∈ S, chiPair ς e x x') * h x'))| ≤
      (Real.sqrt p)⁻¹ ^ k *
        Real.sqrt (2 ^ (recordExp G (Ex \ (P ∪ A)) (witV w) (witW w) ordX ordZ +
            2 * twoCycleCount (witnessIdx P w)) *
          grLeafProd G ς (grGraded p) p n ehat (Ex \ (P ∪ A)) (witV w) (witW w) Cx Cz ordX
            ordZ) / (1 - ehat) ^ k *
        Real.sqrt ((graphLaw G hne).expect (fun x => f x ^ 2)) *
        Real.sqrt ((graphLaw G hne).expect (fun x => h x ^ 2)) := by
  have hςP := sign_pm_of_ne_zero hς (fun e he => hEx e (hcls.1 he))
  have hk := IsWitness.rectKer_opBound_twoCycles hw hp2 h4 ς hςP hcard
  have hker : Sarkozy.Influence.OpBound (injTuples (ZMod p) (witV w)) (injTuples (ZMod p) (witW w))
      (rectKer ς P (witV w) (witW w)) (2^twoCycleCount (witnessIdx P w)*Real.sqrt (Fintype.card (ZMod p))^k) := by
    rw [ZMod.card]
    exact hk
  have hE : ∀ i,grGraded (Fintype.card (ZMod p)) (rowsDeg0 G i) n ≤ ehat := by simpa only [ZMod.card] using hehat
  have h := gr_grouped_extraction_graded hW G ς hς hanti hne hn hE hehat1 Ex P A hEx hcls w hw Cx Cz hcov
    ordX ordZ hordX hordZ hX0 hZ0 hX1 hZ1 (by positivity) hker f h
  rw [ZMod.card] at h
  have hFree : ∀ e ∈ Ex \ (P ∪ A), e.1 ∈ Cx ∨ e.2 ∈ Cz := by
    intro e he
    refine hcov.cover e (mem_union_right _ he) fun hr => ?_
    exact (mem_sdiff.mp he).2 (mem_union.mpr (hw.decided e (mem_sdiff.mp he).1 hr.1 hr.2))
  have hPF := gr_recordFactor_le_leafProd G ς hanti (grErr_graded (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n)
    hehat hehat1 (Ex \ (P ∪ A)) (fun e he => hEx e (mem_sdiff.mp he).1) (witV w) (witW w) Cx Cz
    (fun e he h1 => (hFree e he).resolve_left h1) (fun e he h2 => (hFree e he).resolve_right h2) ordX ordZ
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hPF
    (by positivity : 0 ≤ (2:ℝ)^recordExp G (Ex \ (P ∪ A)) (witV w) (witW w) ordX ordZ))
  have e : (2:ℝ) ^ (recordExp G (Ex \ (P ∪ A)) (witV w) (witW w) ordX ordZ +
      2 * twoCycleCount (witnessIdx P w)) *
      grLeafProd G ς (grGraded p) p n ehat (Ex \ (P ∪ A)) (witV w) (witW w) Cx Cz ordX ordZ =
      ((2:ℝ)^twoCycleCount (witnessIdx P w))^2 *
        (2^recordExp G (Ex \ (P ∪ A)) (witV w) (witW w) ordX ordZ *
          grLeafProd G ς (grGraded p) p n ehat (Ex \ (P ∪ A)) (witV w) (witW w) Cx Cz ordX ordZ) := by
    rw [pow_add,pow_mul']
    ring
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  apply h.trans
  rw [show ∀ a b s : ℝ,a*(b*s)=b*a*s by intros; ring]
  have hz : 0≤(1-ehat)^k := pow_nonneg (by linarith) _
  gcongr


noncomputable def base (G : OrientedGraph U) (ς : U → U → ℤ) (q : ℝ) (n : ℕ)
    (Ex : Finset (U × U)) (c : Finset (U × U) × Finset (U × U)) (R : LeafRecordData U) : ℝ :=
  Real.sqrt (2 ^ (recordExp G (Ex \ (c.1 ∪ c.2)) (witV R.w) (witW R.w) R.ordX R.ordZ +
    2 * twoCycleCount (witnessIdx c.1 R.w)) *
    grLeafProd G ς (grGraded q) q n (gpEhat G q n) (Ex \ (c.1 ∪ c.2)) (witV R.w) (witW R.w) R.Cx R.Cz R.ordX R.ordZ) /
    (1 - gpEhat G q n)^R.k

theorem base_mul (G : OrientedGraph U) (ς : U → U → ℤ) (q : ℝ) (n : ℕ)
    (Ex : Finset (U × U)) (c : Finset (U × U) × Finset (U × U)) (R : LeafRecordData U) :
    base G ς q n Ex c R * grRowsR G (grGraded q) n univ ^ 2 = gpLeafCoef G ς q n Ex c R := by
  unfold base gpLeafCoef
  ring

theorem base_anti (G : OrientedGraph U) (ς : U → U → ℤ) {n : ℕ} {Q q : ℝ} (hQ : 0 < Q)
    (hQq : Q ≤ q) (hS1 : gpEhat G Q n < 1) (Ex : Finset (U × U))
    (c : Finset (U × U) × Finset (U × U)) (R : LeafRecordData U) :
    base G ς q n Ex c R ≤ base G ς Q n Ex c R := by
  have hq : 0 < q := lt_of_lt_of_le hQ hQq
  have he := gpEhat_anti G n hQ hQq
  have hq1 : gpEhat G q n < 1 := lt_of_le_of_lt he hS1
  have hP := gp_leafProdOf_anti G ς hQ hQq hS1 (witV R.w) (witW R.w) R.Cx R.Cz
    (intS G R.ordX (Ex \ (c.1 ∪ c.2)))
    (coverRowS G R.Cz R.ordZ ((Ex \ (c.1 ∪ c.2)).filter (fun e => e.2 ∈ R.Cz)))
    (intS G R.ordZ ((Ex \ (c.1 ∪ c.2)).image Prod.swap))
    (coverRowS G R.Cx R.ordX (((Ex \ (c.1 ∪ c.2)).image Prod.swap).filter
      (fun e => e.2 ∈ R.Cx)))
  unfold base
  have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hP
    (by positivity : (0 : ℝ) ≤ 2 ^ (recordExp G (Ex \ (c.1 ∪ c.2)) (witV R.w) (witW R.w) R.ordX
      R.ordZ + 2 * twoCycleCount (witnessIdx c.1 R.w))))
  exact div_le_div₀ (Real.sqrt_nonneg _) hsq (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem partition (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2)
    (h4 : FourCycleBound p) (G : OrientedGraph U) (ς : U → U → ℤ)
    (hς : ∀ j k, ς j k = 0 ∨ ς j k = 1 ∨ ς j k = -1) (hanti : ∀ j k, ς k j = -ς j k)
    (hne : (injLabellings (ZMod p) G).Nonempty) {n : ℕ} (hn : Fintype.card U ≤ n)
    (Ex : Finset (U × U)) (hEx : ∀ e ∈ Ex, ς e.1 e.2 ≠ 0)
    (𝔓 : Finset (Finset (U × U) × Finset (U × U)))
    (h𝔓 : IsExactPartition Ex 𝔓 (nonstars Ex))
    (rec : Finset (U × U) × Finset (U × U) → LeafRecordData U)
    (hrec : ∀ c ∈ 𝔓, (rec c).Valid Ex c) {Q : ℝ} (hQ : 0 < Q) (hQp : Q ≤ p)
    (hS1 : gpEhat G Q n < 1) (f h : (U → ZMod p) → ℝ) :
    |(graphLaw G hne).expect (fun x => f x * (graphLaw G hne).expect (fun x' =>
        (∑ S ∈ nonstars Ex, ∏ e ∈ S, chiPair ς e x x') * h x'))| ≤
      (∑ c ∈ 𝔓, (Real.sqrt p)⁻¹ ^ (rec c).k * base G ς Q n Ex c (rec c)) *
        Real.sqrt ((graphLaw G hne).expect (fun x => f x ^ 2)) *
        Real.sqrt ((graphLaw G hne).expect (fun x => h x ^ 2)) := by
  set μ := graphLaw G hne
  have hsplit : ∀ x x' : U → ZMod p, ∑ S ∈ nonstars Ex, ∏ e ∈ S, chiPair ς e x x' =
      ∑ c ∈ 𝔓, ∑ S ∈ cls Ex c.1 c.2, ∏ e ∈ S, chiPair ς e x x' := by
    intro x x'
    rw [← h𝔓.2.2, sum_biUnion h𝔓.2.1]
  have hlin : μ.expect (fun x => f x * μ.expect (fun x' =>
      (∑ S ∈ nonstars Ex, ∏ e ∈ S, chiPair ς e x x') * h x')) =
      ∑ c ∈ 𝔓, μ.expect (fun x => f x * μ.expect (fun x' =>
        (∑ S ∈ cls Ex c.1 c.2, ∏ e ∈ S, chiPair ς e x x') * h x')) := by
    simp_rw [hsplit, sum_mul]
    rw [← leaf_expect_finset_sum]
    refine μ.expect_congr fun x => ?_
    rw [leaf_expect_finset_sum, mul_sum]
  rw [hlin]
  have hpQ : (0 : ℝ) < p := lt_of_lt_of_le hQ hQp
  have hp1 : gpEhat G p n < 1 := lt_of_le_of_lt (gpEhat_anti G n hQ hQp) hS1
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun c hc => ?_
  have hv := hrec c hc
  have hcls : IsClassDatum Ex (c.1, c.2) := h𝔓.1 c hc
  have hb := leaf hW hp2 h4 G ς hς hanti hne hn
    (fun i => grGraded_le_gpEhat G hpQ n i) hp1 Ex c.1 c.2 hEx hcls (rec c).w hv.witness
    hv.twoCycles (rec c).Cx (rec c).Cz hv.cover (rec c).ordX (rec c).ordZ hv.injX hv.injZ
    hv.segX0 hv.segZ0 hv.segX1 hv.segZ1 f h
  refine hb.trans ?_
  have hco := base_anti G ς hQ hQp hS1 Ex c (rec c)
  unfold base at hco
  have hX : 0 ≤ (Real.sqrt p)⁻¹ ^ (rec c).k * Real.sqrt (μ.expect (fun x => f x ^ 2)) *
      Real.sqrt (μ.expect (fun x => h x ^ 2)) := by positivity
  calc (Real.sqrt p)⁻¹ ^ (rec c).k *
        Real.sqrt (2 ^ (recordExp G (Ex \ (c.1 ∪ c.2)) (witV (rec c).w) (witW (rec c).w)
            (rec c).ordX (rec c).ordZ + 2 * twoCycleCount (witnessIdx c.1 (rec c).w)) *
          grLeafProd G ς (grGraded p) p n (gpEhat G p n) (Ex \ (c.1 ∪ c.2)) (witV (rec c).w)
            (witW (rec c).w) (rec c).Cx (rec c).Cz (rec c).ordX (rec c).ordZ) / (1 - gpEhat G p n) ^ (rec c).k *
        Real.sqrt (μ.expect (fun x => f x ^ 2)) * Real.sqrt (μ.expect (fun x => h x ^ 2))
      = ((Real.sqrt p)⁻¹ ^ (rec c).k * Real.sqrt (μ.expect (fun x => f x ^ 2)) *
          Real.sqrt (μ.expect (fun x => h x ^ 2))) *
        (Real.sqrt (2 ^ (recordExp G (Ex \ (c.1 ∪ c.2)) (witV (rec c).w) (witW (rec c).w)
            (rec c).ordX (rec c).ordZ + 2 * twoCycleCount (witnessIdx c.1 (rec c).w)) *
          grLeafProd G ς (grGraded p) p n (gpEhat G p n) (Ex \ (c.1 ∪ c.2)) (witV (rec c).w)
            (witW (rec c).w) (rec c).Cx (rec c).Cz (rec c).ordX (rec c).ordZ) / (1 - gpEhat G p n) ^ (rec c).k) := by ring
    _ ≤ ((Real.sqrt p)⁻¹ ^ (rec c).k * Real.sqrt (μ.expect (fun x => f x ^ 2)) *
          Real.sqrt (μ.expect (fun x => h x ^ 2))) * base G ς Q n Ex c (rec c) :=
        mul_le_mul_of_nonneg_left hco hX
    _ = _ := by ring


theorem grouped (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2)
    (h4 : FourCycleBound p) (G : OrientedGraph U) (ς : U → U → ℤ)
    (hς : ∀ j k, ς j k = 0 ∨ ς j k = 1 ∨ ς j k = -1) (hanti : ∀ j k, ς k j = -ς j k)
    (hne : (injLabellings (ZMod p) G).Nonempty) {n : ℕ} (hn : Fintype.card U ≤ n)
    (Ex : Finset (U × U)) (hEx : ∀ e ∈ Ex, ς e.1 e.2 ≠ 0)
    (𝔓 : Finset (Finset (U × U) × Finset (U × U)))
    (h𝔓 : IsExactPartition Ex 𝔓 (nonstars Ex))
    (rec : Finset (U × U) × Finset (U × U) → LeafRecordData U)
    (hrec : ∀ c ∈ 𝔓, (rec c).Valid Ex c) {Q : ℝ} (hQ : 0 < Q) (hQp : Q ≤ p)
    (hS1 : gpEhat G Q n < 1) (f h : (U → ZMod p) → ℝ) :
    |(graphLaw G hne).expect (fun x => f x * (graphLaw G hne).expect (fun x' =>
        (∑ S ∈ nonstars Ex, ∏ e ∈ S, chiPair ς e x x') * h x'))| ≤
      (∑ k ∈ 𝔓.image (fun c => (rec c).k),
          (∑ c ∈ 𝔓.filter (fun c => (rec c).k = k), base G ς Q n Ex c (rec c)) *
            (Real.sqrt p)⁻¹ ^ k) *
        Real.sqrt ((graphLaw G hne).expect (fun x => f x ^ 2)) *
        Real.sqrt ((graphLaw G hne).expect (fun x => h x ^ 2)) := by
  refine (partition hW hp2 h4 G ς hς hanti hne hn Ex hEx 𝔓 h𝔓 rec hrec hQ
    hQp hS1 f h).trans (le_of_eq ?_)
  congr 2
  rw [← sum_fiberwise_of_maps_to (g := fun c => (rec c).k) (t := 𝔓.image (fun c => (rec c).k))
    (fun c hc => mem_image_of_mem _ hc)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun c hc => ?_
  rw [(mem_filter.mp hc).2]
  ring

end Sarkozy.ExtractionK.SharpHistorical
