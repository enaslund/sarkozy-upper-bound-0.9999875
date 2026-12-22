module

public import Sarkozy.UpperCapsPaper.RouteB
public import Sarkozy.UpperCapsPaper.HistoricalGraphPrices
public import Sarkozy.F3Kernel.FullCertificateBound
public import Sarkozy.SpectralD.CxNonstar

/-!
# What the paper's coefficient tables assert at the 19 anchors

`cert:upper-root-caps` (first item: the coefficient tables `LL20_coefficients.json`,
`LL22_coefficients.json` at the 19 anchors `2⁴⁷, …, 2⁵²`, `167·2⁴⁰`, `j·2⁴²`), with
`cor:extraction-leaf`(b) and `lem:record:direct-star-inputs`(iii).

* `NonstarFormBound Q C₂ C₃ C₄`: at every prime `p ≥ Q` (Weil's bound and the four-cycle bound
  at `p` given), the nonstar form of the LL20 root cut on the actual half law is at most
  `(C₂ p⁻¹ + C₃ p^{-3/2} + C₄ p⁻²) ‖f‖ ‖h‖`. This is the form of
  `F3Kernel.LL20_full_nonstar_bound`, and the conclusion of `cor:extraction-leaf`(b):
  `‖T_ns‖ ≤ ∑_k C_k(Q) p^{-k/2}`.
* `HistoricalSums` checks all 114 decimal endpoints against the two historical integer
  sums at each witness size and anchor, including the full-row and witness-denominator factors.
  `ll20_historical_rounded` below identifies the corresponding 57 rounded LL20 inputs.
* `nonstarAnchorTables_of_partition` derives all 19 analytic LL20 estimates from the exhaustive
  partition, its extraction witnesses and its grouped parity sums. `make root-caps`
  supplies these finite inputs by independent replay outside Lean. The smaller F3 partition
  has its own kernel-checked bound from `2⁶⁰`, proved in `nonstarFormBound_F3`.

The Route B packages (`RouteB.lean`) take their nonstar input `C₂ r + C₃ r² + C₄ r³` (normalized by
`r`) at the band start: these are the anchor coefficients interpolated log-convexly
(`lem:logconvex-coefficients`), as in `even_root_evidence.coefficients` of the band records.
`NonstarFormBound.routeB_norm` gives the norm bound for the concrete complex kernel
`kernelOpC μ nsKer` that can serve as `Tns`. The simultaneous frame and collision
estimates in the existential `RouteBData` still require separate proofs.
-/

@[expose] public section

open Finset

namespace Sarkozy.UpperCapsPaper

open Sarkozy Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK

/-- **The nonstar form bound of LL20 from `Q` on** (`cor:extraction-leaf`(b)):
`|E_x[f(x) E_y[(∑_{S nonstar} ∏_{e ∈ S} χ_e(x, y)) h(y)]]| ≤ (∑_k C_k p^{-k/2}) ‖f‖ ‖h‖` on the
actual half law, at every prime `p ≥ Q` with Weil's bound and the four-cycle bound. -/
def NonstarFormBound (Q C₂ C₃ C₄ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], WeilBound (ZMod p) → p ≠ 2 → FourCycleBound p → Q ≤ p →
    ∀ (hne : (injLabellings (ZMod p) SpectralD.Root.LL20.G).Nonempty)
      (f h : (SpectralD.Root.LL20.cut.Half → ZMod p) → ℝ),
      |(SpectralD.Root.LL20.halfLaw hne).expect (fun x => f x *
        (SpectralD.Root.LL20.halfLaw hne).expect (fun y =>
          (∑ S ∈ nonstars SpectralD.Root.LL20.crossPairs,
            ∏ e ∈ S, chiPair SpectralD.Root.LL20.sgn e x y) * h y))| ≤
        (C₂ * (√(p : ℝ))⁻¹ ^ 2 + C₃ * (√(p : ℝ))⁻¹ ^ 3 + C₄ * (√(p : ℝ))⁻¹ ^ 4) *
          √((SpectralD.Root.LL20.halfLaw hne).expect (fun x => f x ^ 2)) *
          √((SpectralD.Root.LL20.halfLaw hne).expect (fun x => h x ^ 2))

/-- Express the historical nonstar form estimate in the normalization consumed by
`RouteBPrime`. The vertex coordinate multiplies the normalized coefficient once. -/
theorem NonstarFormBound.routeB {Q C₂ C₃ C₄ : ℝ} (H : NonstarFormBound Q C₂ C₃ C₄)
    {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2) (h4 : FourCycleBound p)
    (hQ : Q ≤ p) (x : UpperReference.Box Q) (hx : x.1 = (√(p : ℝ))⁻¹)
    (hne : (injLabellings (ZMod p) SpectralD.Root.LL20.G).Nonempty)
    (f h : (SpectralD.Root.LL20.cut.Half → ZMod p) → ℝ) :
    |(SpectralD.Root.LL20.halfLaw hne).expect (fun u => f u *
      (SpectralD.Root.LL20.halfLaw hne).expect (fun v =>
        (∑ S ∈ nonstars SpectralD.Root.LL20.crossPairs,
          ∏ e ∈ S, chiPair SpectralD.Root.LL20.sgn e u v) * h v))| ≤
      (x.1 * nonstarPoly C₂ C₃ C₄ x) *
        √((SpectralD.Root.LL20.halfLaw hne).expect (fun u => f u ^ 2)) *
        √((SpectralD.Root.LL20.halfLaw hne).expect (fun v => h v ^ 2)) := by
  rw [nonstarPoly_physical, hx]
  exact H p hW hp2 h4 hQ hne f h

open SpectralD.Cx in
/-- Since a real kernel acts on real and imaginary coordinates separately, its norm bound
on the real Euclidean space gives the same bound on the complex realization. -/
theorem kernelOpC_norm_le_of_real {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (k : Ω → Ω → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ v, ‖Spectral.kernelOp μ k v‖ ≤ B * ‖v‖)
    (v : EuclideanSpace ℂ Ω) : ‖kernelOpC μ.weight k v‖ ≤ B * ‖v‖ := by
  let part (f : ℂ → ℝ) (w : EuclideanSpace ℂ Ω) : EuclideanSpace ℝ Ω :=
    WithLp.toLp 2 (fun i => f (w.ofLp i))
  have hparts (w : EuclideanSpace ℂ Ω) :
      ‖w‖ ^ 2 = ‖part Complex.re w‖ ^ 2 + ‖part Complex.im w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change ‖w.ofLp i‖ ^ 2 = (w.ofLp i).re ^ 2 + (w.ofLp i).im ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hre : part Complex.re (kernelOpC μ.weight k v) = Spectral.kernelOp μ k (part Complex.re v) := by
    ext i
    change ((kernelOpC μ.weight k v).ofLp i).re = _
    simp [kernelOpC_ofLp, Spectral.kernelOp_ofLp, part, Complex.re_sum, Complex.mul_re]
  have him : part Complex.im (kernelOpC μ.weight k v) = Spectral.kernelOp μ k (part Complex.im v) := by
    ext i
    change ((kernelOpC μ.weight k v).ofLp i).im = _
    simp [kernelOpC_ofLp, Spectral.kernelOp_ofLp, part, Complex.im_sum, Complex.mul_im]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  rw [hparts, hre, him, mul_pow, hparts v, mul_add]
  exact add_le_add (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h (part Complex.re v)) 2)
    (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h (part Complex.im v)) 2)

open SpectralD in
/-- The historical form bound supplies the nonstar norm input on the concrete complex
operator of Route B, with no change in the constant. -/
theorem NonstarFormBound.routeB_norm {Q C₂ C₃ C₄ : ℝ} (H : NonstarFormBound Q C₂ C₃ C₄)
    (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (h₄ : 0 ≤ C₄)
    {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2) (h4 : FourCycleBound p)
    (hQ : Q ≤ p) (x : UpperReference.Box Q) (hx : x.1 = (√(p : ℝ))⁻¹)
    (hne : (injLabellings (ZMod p) Root.LL20.G).Nonempty)
    (v : EuclideanSpace ℂ (Root.LL20.cut.Half → ZMod p)) :
    ‖Cx.kernelOpC (Root.LL20.halfLaw hne).weight (Cx.nsKer Root.LL20) v‖ ≤
      (x.1 * nonstarPoly C₂ C₃ C₄ x) * ‖v‖ := by
  have hB := mul_nonneg x.2.1.le ((nonstarPoly_admissible h₂ h₃ h₄).2 x)
  apply kernelOpC_norm_le_of_real _ _ hB
  intro w
  apply Cx.kernelOp_norm_le_of_bilinear _ _ hB
  intro f g
  simpa only [Cx.nsKer_eq] using H.routeB hW hp2 h4 hQ x hx hne f g

/-- The `j`-th row `(Q, C₂, C₃, C₄)` of the LL20 coefficient tables. -/
def ll20Row (j : Fin 19) : ℚ × ℚ × ℚ × ℚ := ll20Anchors.getD j.val (0, 0, 0, 0)

/-- The archived LL20 input corresponding to anchor index `j` and witness size `k`. -/
def historicalEntry20 (j : Fin 19) (k : ℕ) : HistoricalSums.Entry :=
  HistoricalSums.ll20.getD (3 * j.val + (k - 2)) default

/-- Rounded integer upper cap for the three historical witness sizes. -/
def historicalCap20 (j : Fin 19) (k : ℕ) : ℚ :=
  if k = 2 then (ll20Row j).2.1 else if k = 3 then (ll20Row j).2.2.1 else (ll20Row j).2.2.2

/-- The 57 decimal upper endpoints in the historical LL20 file round upward to exactly
the integer table consumed by the Lean band packages. The check includes the anchor and
witness size, so a row or column permutation is observable. -/
theorem ll20_historical_rounded : ∀ (j : Fin 19) (k : Fin 3),
    let e := HistoricalSums.ll20.getD (3 * j.val + k.val) default
    let row := ll20Row j
    let C := if k.val = 0 then row.2.1 else if k.val = 1 then row.2.2.1 else row.2.2.2
    (e.anchor : ℚ) = row.1 ∧ e.size = k.val + 2 ∧
      C - 1 < (e.numerator : ℚ) / e.denominator ∧ (e.numerator : ℚ) / e.denominator ≤ C := by
  decide +kernel

/-- The LL22 entries use the same 19 anchors and the same ordered witness sizes. -/
theorem ll22_historical_coordinates : ∀ (j : Fin 19) (k : Fin 3),
    let e := HistoricalSums.ll22.getD (3 * j.val + k.val) default
    (e.anchor : ℚ) = (ll20Row j).1 ∧ e.size = k.val + 2 := by
  decide +kernel

/-- The real price computed from the historical integer sums is bounded by the integer
table used in the Lean band packages. -/
theorem historicalEntry20_price_le (j : Fin 19) (k : ℕ) (hk : k ∈ ({2, 3, 4} : Finset ℕ)) :
    HistoricalSums.coefficient 12 24 (historicalEntry20 j k) ≤ (historicalCap20 j k : ℝ) := by
  let idx := 3 * j.val + (k - 2)
  have hk' : k = 2 ∨ k = 3 ∨ k = 4 := by simpa only [mem_insert, mem_singleton] using hk
  have hi : idx < HistoricalSums.ll20.length := by
    rw [HistoricalSums.ll20_checks.1]
    dsimp only [idx]
    have := j.isLt
    omega
  have hm : historicalEntry20 j k ∈ HistoricalSums.ll20 := by
    rw [historicalEntry20, List.getD_eq_getElem _ _ hi]
    apply List.getElem_mem
  apply (HistoricalSums.ll20_coefficient_le _ hm).trans
  have hround (t : Fin 3) := (ll20_historical_rounded j t).2.2.2
  have hrat : ((historicalEntry20 j k).numerator : ℚ) / (historicalEntry20 j k).denominator ≤
      historicalCap20 j k := by
    rcases hk' with rfl | rfl | rfl
    · exact hround 0
    · exact hround 1
    · exact hround 2
  simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hrat

/-- **What the LL20 coefficient tables assert at the 19 anchors** (`cert:upper-root-caps`, first
item; `cor:extraction-leaf`(b)): the nonstar form bound with each row's coefficients from its
anchor on. This is a hypothesis in Lean. From the repository root, `make root-caps`
regenerates its historical partition, verifies every leaf, and recomputes the 19 coefficient triples. -/
def NonstarAnchorTables : Prop :=
  ∀ j : Fin 19, NonstarFormBound (ll20Row j).1 (ll20Row j).2.1 (ll20Row j).2.2.1 (ll20Row j).2.2.2

/-- The 19 anchors are increasing, from `2⁴⁷` to `2⁵²`, with nonnegative coefficients (kernel). -/
theorem ll20Anchors_sorted : ∀ j : Fin 19,
    (2 : ℚ) ^ 47 ≤ (ll20Row j).1 ∧ (ll20Row j).1 ≤ 2 ^ 52 ∧ 0 ≤ (ll20Row j).2.1 ∧
      0 ≤ (ll20Row j).2.2.1 ∧ 0 ≤ (ll20Row j).2.2.2 ∧
      (∀ i : Fin 19, i < j → (ll20Row i).1 < (ll20Row j).1) := by
  decide +kernel

/-- At all tabulated low-band starts, the leading term of the old normalization alone
exceeds 163. Squaring clears the square root: `C₂² > 163² Q`. -/
theorem ll20Anchors_old_scale : ∀ j : Fin 19,
    167 * 2 ^ 40 ≤ (ll20Row j).1 → (ll20Row j).1 < 2 ^ 52 →
    163 ^ 2 * (ll20Row j).1 < (ll20Row j).2.1 ^ 2 := by
  decide +kernel

/-- At `Q = 2⁴⁸` the correct physical nonstar term lies between 0.00038478 and
0.00038479, even for the upward-rounded integer coefficients in the Lean table. -/
theorem ll20_nonstar_at_two48 :
    let row := ll20Row 12
    let x := topBox (p₀ := (2 : ℝ) ^ 48) (by positivity)
    row.1 = 2 ^ 48 ∧
      38478 / (10 : ℝ) ^ 8 < x.1 * nonstarPoly row.2.1 row.2.2.1 row.2.2.2 x ∧
      x.1 * nonstarPoly row.2.1 row.2.2.1 row.2.2.2 x < 38479 / (10 : ℝ) ^ 8 := by
  have hrow : ll20Row 12 = (2 ^ 48, 8015547760, 1661690468190887546,
      351256020287600130249152) := by decide +kernel
  have hs : Real.sqrt ((2 : ℝ) ^ 48) = 2 ^ 24 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    norm_num
  simp only [hrow, nonstarPoly, topBox, hs]
  norm_num

/-- **An anchor serves every later point with larger coefficients.** -/
theorem NonstarFormBound.mono {Q C₂ C₃ C₄ Q' C₂' C₃' C₄' : ℝ} (h : NonstarFormBound Q C₂ C₃ C₄)
    (hQ : Q ≤ Q') (h₂ : C₂ ≤ C₂') (h₃ : C₃ ≤ C₃') (h₄ : C₄ ≤ C₄') :
    NonstarFormBound Q' C₂' C₃' C₄' := by
  intro p _ hW hp2 h4 hp hne f g
  refine (h p hW hp2 h4 (hQ.trans hp) hne f g).trans ?_
  have hr : 0 ≤ (√(p : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpoly : C₂ * (√(p : ℝ))⁻¹ ^ 2 + C₃ * (√(p : ℝ))⁻¹ ^ 3 + C₄ * (√(p : ℝ))⁻¹ ^ 4 ≤
      C₂' * (√(p : ℝ))⁻¹ ^ 2 + C₃' * (√(p : ℝ))⁻¹ ^ 3 + C₄' * (√(p : ℝ))⁻¹ ^ 4 := by
    have a := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hr 2)
    have b := mul_le_mul_of_nonneg_right h₃ (pow_nonneg hr 3)
    have c := mul_le_mul_of_nonneg_right h₄ (pow_nonneg hr 4)
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

private theorem historicalEntry20_coordinates (j : Fin 19) (k : ℕ)
    (hk : k ∈ ({2, 3, 4} : Finset ℕ)) :
    ((historicalEntry20 j k).anchor : ℚ) = (ll20Row j).1 ∧ (historicalEntry20 j k).size = k := by
  have hc (t : Fin 3) := And.intro (ll20_historical_rounded j t).1 (ll20_historical_rounded j t).2.1
  have hk' : k = 2 ∨ k = 3 ∨ k = 4 := by simpa only [mem_insert, mem_singleton] using hk
  rcases hk' with rfl | rfl | rfl
  · exact hc 0
  · exact hc 1
  · exact hc 2

open F3Kernel in
/-- Turn an exhaustive LL20 leaf partition in the physical graph coordinates into the
19 analytic anchor estimates. The three finite per-degree sums are computed on the
same certified partition for every anchor. -/
theorem nonstarAnchorTables_of_partition
    (classes : Finset (Finset (Fin 36 × Fin 36) × Finset (Fin 36 × Fin 36)))
    (hc : IsExactPartition (decT LL20.ET) classes (nonstars (decT LL20.ET)))
    (records : Finset (Fin 36 × Fin 36) × Finset (Fin 36 × Fin 36) → LeafRecordData (Fin 36))
    (hv : ∀ c ∈ classes, (records c).Valid (decT LL20.ET) c)
    (hs : ∀ c ∈ classes, (records c).k ∈ ({2, 3, 4} : Finset ℕ))
    (hcost : ∀ (j : Fin 19) (k : ℕ), k ∈ ({2, 3, 4} : Finset ℕ) →
      ∑ c ∈ classes.filter (fun c => (records c).k = k),
        historicalLeafPrice GraphData.graph20 GraphData.sign20 (ll20Row j).1 (decT LL20.ET) c (records c)
        ≤ parityPrice (historicalEntry20 j k)) : NonstarAnchorTables := by
  classical
  intro j p _ hW hp2 h4 hQp hne f h
  let Q : ℝ := (ll20Row j).1
  have hQlo : (2 : ℝ) ^ 46 ≤ Q := by
    dsimp only [Q]
    have hj := (ll20Anchors_sorted j).1
    exact_mod_cast (show (2 : ℚ) ^ 46 ≤ (ll20Row j).1 from (by norm_num : (2 : ℚ)^46 ≤ 2^47).trans hj)
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQlo
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 46) = 2 ^ 23 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    norm_num
  have hS1 : gpEhat GraphData.graph20 Q 36 < 1 := by
    refine (gpEhat_anti GraphData.graph20 36 (by positivity) hQlo).trans_lt ?_
    refine ((grErr_graded (q := (2 : ℝ)^46) (by positivity) 36).mono 36 (by norm_num)
      _ _ GraphData.degree20_sup).trans_lt ?_
    rw [gp_grGraded_eq (by positivity), hsqrt]
    norm_num [gradedA, gradedB]
  let r := (Real.sqrt (p : ℝ))⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let cost (c : Finset (Fin 36 × Fin 36) × Finset (Fin 36 × Fin 36)) :=
    gpLeafCoef GraphData.graph20 GraphData.sign20 Q 36 (decT LL20.ET) c (records c)
  have hgroup (k : ℕ) (hk : k ∈ ({2, 3, 4} : Finset ℕ)) :
      ∑ c ∈ classes.filter (fun c => (records c).k = k), cost c ≤
        HistoricalSums.coefficient 12 24 (historicalEntry20 j k) := by
    obtain ⟨hanchor, hsize⟩ := historicalEntry20_coordinates j k hk
    have hreal : ((historicalEntry20 j k).anchor : ℝ) = Q := by
      simpa only [Q, Rat.cast_natCast] using congrArg (fun a : ℚ => (a : ℝ)) hanchor
    rw [historical_price_graph20 _ (hreal.trans_gt hQpos), hreal, hsize]
    unfold cost
    rw [sum_gpLeafCoef]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hcost j k hk) (sq_nonneg _))
      (pow_nonneg (sub_nonneg.mpr hS1.le) _)
  have hpowers : ∑ c ∈ classes, r ^ (records c).k * cost c ≤
      (ll20Row j).2.1 * r ^ 2 + (ll20Row j).2.2.1 * r ^ 3 + (ll20Row j).2.2.2 * r ^ 4 := by
    calc
      _ = ∑ k ∈ ({2, 3, 4} : Finset ℕ),
            (∑ c ∈ classes.filter (fun c => (records c).k = k), cost c) * r ^ k := by
        rw [← sum_fiberwise_of_maps_to (g := fun c => (records c).k)
          (t := ({2, 3, 4} : Finset ℕ)) hs]
        apply sum_congr rfl
        intro k hk
        rw [sum_mul]
        apply sum_congr rfl
        intro c hmem
        rw [(mem_filter.mp hmem).2, mul_comm]
      _ ≤ ∑ k ∈ ({2, 3, 4} : Finset ℕ), (historicalCap20 j k : ℝ) * r ^ k := by
        exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ((hgroup k hk).trans
          (historicalEntry20_price_le j k hk)) (pow_nonneg hr _)
      _ = _ := by norm_num [historicalCap20]; ring
  have hhalf := SpectralD.Root.LL20.half_nonempty hne
  have hcoord := GraphData.pullbackGraph_nonempty _ GraphData.equiv20 hhalf
  have hb := nonstar_bound_equiv GraphData.graph20 SpectralD.Root.LL20.halfGraph
    GraphData.equiv20 (GraphData.mem_pullbackGraph _ _) hcoord hhalf
    (decT LL20.ET) GraphData.sign20 SpectralD.Root.LL20.sgn (fun _ _ => rfl)
    (fun u v => (gp_extraction_leaf_partition hW hp2 h4 GraphData.graph20 GraphData.sign20
      GraphData.sign20_values GraphData.sign20_antisymm hcoord (by decide : Fintype.card (Fin 36) ≤ 36)
      (decT LL20.ET) (fun _ he => GraphData.sign20_cross he) classes hc records hv hQpos hQp hS1
      u v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpowers
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) f h
  rw [GraphData.cross20_map] at hb
  exact hb

/-- **Non-vacuity of the form**: from `2⁶⁰` on, the nonstar form bound holds with the coefficients
of the kernel-checked F3 certificate (Codex's `F3Kernel.LL20_full_nonstar_bound`, R2's
partition). -/
theorem nonstarFormBound_F3 :
    NonstarFormBound (2 ^ 60) (F3Kernel.coefficientCap20 2) (F3Kernel.coefficientCap20 3)
      (F3Kernel.coefficientCap20 4) := by
  intro p _ hW hp2 h4 hp hne f h
  have hp' : F3Kernel.productionAnchor ≤ p := by
    have : ((2 : ℕ) ^ 60 : ℝ) ≤ p := by exact_mod_cast hp
    unfold F3Kernel.productionAnchor
    exact_mod_cast this
  have key := F3Kernel.LL20_full_nonstar_bound hW hp2 h4 hp' hne f h
  have hpoly : F3Kernel.productionPolynomial F3Kernel.coefficientCap20 p =
      (F3Kernel.coefficientCap20 2 : ℝ) * (√(p : ℝ))⁻¹ ^ 2 +
        (F3Kernel.coefficientCap20 3 : ℝ) * (√(p : ℝ))⁻¹ ^ 3 +
        (F3Kernel.coefficientCap20 4 : ℝ) * (√(p : ℝ))⁻¹ ^ 4 := by
    unfold F3Kernel.productionPolynomial
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hpoly] at key
  exact key

end Sarkozy.UpperCapsPaper
