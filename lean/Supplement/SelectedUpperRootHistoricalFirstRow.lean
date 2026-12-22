module

public import Supplement.SelectedUpperRootHistoricalTokenTest
public import Supplement.SelectedUpperRootHistoricalLowData

/-! Certificate 27.9, first LL20 row. At the historical anchor
`167 * 2^40` there is no interpolation. Six integer comparisons, on
three witness sizes and two exponent parities, suffice to bound the
physical nonstar operator once the same token forest covers its domain. -/

@[expose] public section

namespace Sarkozy.HistoricalHigh

open Finset F3Kernel Extraction ExtractionK HistoricalAssembly HistoricalForest
open UpperCapsPaper UpperCapsPaper.StarPivot Labellings Spectral SpectralD

/-- Check all witnesses, total Boolean mass, and the six published integer
allowances at just one LL20 anchor, starting with an empty forest. -/
noncomputable def acceptsLL20Anchor (j : Fin 19) (blocks : List (List ℕ)) : Bool :=
  match readChunks F3Kernel.LL20 0 blocks with
  | none => false
  | some cs =>
    let os := chunksOutputs F3Kernel.LL20 0 cs
    decide (chunksMass cs = 2^384 - 147001 ∧ ∀ i : Fin 3,
      let k := i.val+2
      let e := historicalEntry20 j k
      weightSum os k (evenAt .ll20 j) ≤ e.evenSum ∧
      weightSum os k (oddAt .ll20 j) ≤ e.oddSum)

/-- The LL20 assumption of the selected theorem supplies a single full
forest that passes all nineteen individual six-integer tests. -/
theorem LL20_anchors_of_paid (paid : RecordInduction.UpperPrime.RootFrame.HistoricalGrid.Paid .chamber) :
    ∃ blocks, ∀ j, acceptsLL20Anchor j blocks = true := by
  obtain ⟨_, _, _, span, ordered, low, _⟩ := paid
  obtain ⟨cs, ac, hc, prices⟩ := low_of_gap span ordered low
  change ChunksAccepted F3Kernel.LL20 0 cs at ac
  have cover := family_of_coverage .ll20 ac hc
  change chunksFamily F3Kernel.LL20 cs = nonstars (decT F3Kernel.LL20.ET) at cover
  have mass := chunks_mass_card LL20_matrixWordM LL20_wellFormedT LL20_coherent ac
  rw [cover,card_nonstars_eq_mass,LL20_nonstarMass] at mass
  refine ⟨cs.map CertificateChunk.tokens, fun j => ?_⟩
  simp only [acceptsLL20Anchor,readChunks_of_accepted ac,decide_eq_true_eq]
  refine ⟨mass,fun i => prices j (i.val+2) ?_⟩
  fin_cases i <;> decide

private theorem six_price (j : Fin 19) (os : List LeafOutput)
    (sums : ∀ i : Fin 3, let k := i.val+2; let e := historicalEntry20 j k
      weightSum os k (evenAt .ll20 j) ≤ e.evenSum ∧ weightSum os k (oddAt .ll20 j) ≤ e.oddSum)
    {r : ℝ} (hr : 0 ≤ r) :
    partialPolynomial GraphData.graph20 (ll20Row j).1 r os (evenAt .ll20 j) (oddAt .ll20 j) ≤
      ∑ k ∈ ({2,3,4} : Finset ℕ), (LowInterpolation.cap .ll20 j k : ℝ)*r^k := by
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  let i : Fin 3 := ⟨k-2, by simp only [mem_insert, mem_singleton] at hk; omega⟩
  have hi : i.val+2=k := by simp only [mem_insert, mem_singleton] at hk; dsimp [i]; omega
  obtain ⟨he,ho⟩ := hi ▸ sums i
  have hs := (ll20_historical_rounded j i).2.1
  have ha := (ll20_historical_rounded j i).1
  change (historicalEntry20 j (i.val+2)).size = i.val+2 at hs
  change ((historicalEntry20 j (i.val+2)).anchor : ℚ) = (ll20Row j).1 at ha
  rw [hi] at hs ha
  let e := historicalEntry20 j k
  have hQ : (0:ℝ) < (ll20Row j).1 := by
    exact_mod_cast ((by norm_num : (0:ℚ) < 2^47).trans_le (ll20Anchors_sorted j).1)
  have haR : (e.anchor:ℝ) = (ll20Row j).1 := by exact_mod_cast ha
  have hweight : dyadicPrice k (weightSum os k (evenAt .ll20 j))
      (weightSum os k (oddAt .ll20 j)) ≤ parityPrice e := by
    unfold dyadicPrice parityPrice
    rw [show e.size = k from hs]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add (by exact_mod_cast he)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ho) (Real.sqrt_nonneg _))
  have idx : 3*j.val+(k-2) < HistoricalSums.ll20.length := by
    rw [HistoricalSums.ll20_checks.1]
    have := j.isLt
    omega
  have mem : e ∈ HistoricalSums.ll20 := by
    dsimp [e,historicalEntry20]
    rw [List.getD_eq_getElem _ _ idx]
    exact List.getElem_mem ..
  have decimal : HistoricalSums.coefficient 12 24 e ≤ (LowInterpolation.cap .ll20 j k : ℝ) := by
    simpa only [LowInterpolation.cap,HistoricalForest.entry,e,Rat.cast_div,Rat.cast_natCast] using HistoricalSums.ll20_coefficient_le e mem
  apply le_trans _ decimal
  rw [historical_price_graph20 e (haR.trans_gt hQ), haR, show e.size = k from hs, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hweight
    (completionFactor_nonneg GraphData.graph20 _ 36 k (anchor_ehat .ll20 j))

/-- A six-integer anchor certificate controls both real and complex full
operators, for every prime above that single anchor. -/
theorem LL20_exact_operator_of_six (j : Fin 19) {blocks : List (List ℕ)}
    (pass : acceptsLL20Anchor j blocks = true) {p : ℕ} [Fact p.Prime]
    (w : WeilBound (ZMod p)) (four : FourCycleBound p) (hp : ((ll20Row j).1:ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) w
    let r := (Real.sqrt (p:ℝ))⁻¹
    let B := ∑ k ∈ ({2,3,4}:Finset ℕ), (LowInterpolation.cap .ll20 j k : ℝ)*r^k
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL20 hne)‖ ≤ B ∧
      ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
        (Cx.nsKer (p := p) Root.LL20))‖ ≤ B := by
  intro hne r B
  cases hx : readChunks F3Kernel.LL20 0 blocks with
  | none => simp [acceptsLL20Anchor, hx] at pass
  | some cs =>
    simp only [acceptsLL20Anchor, hx, decide_eq_true_eq] at pass
    have ac := readChunks_accepted hx
    have cover := HistoricalRoots.family_eq_nonstars LL20_matrixWordM LL20_wellFormedT LL20_coherent ac
      (pass.1.trans LL20_nonstarMass.symm)
    have kernel : partialKernel (p:=p) F3Kernel.LL20 cs GraphData.equiv20 GraphData.sign20 =
        Cx.nsKer (p:=p) Root.LL20 := by
      funext x y
      unfold partialKernel
      rw [cover, Cx.nsKer_eq, ←GraphData.cross20_map]
      exact (nonstar_kernel_equiv GraphData.equiv20 (decT F3Kernel.LL20.ET)
        GraphData.sign20 Root.LL20.sgn (fun _ _ => rfl) x y).symm
    obtain ⟨hR,hC⟩ := LL20_partial_weights ac j w four hp
    rw [kernel] at hR hC
    have cap := six_price j _ pass.2 (r:=r) (by dsimp [r]; positivity)
    exact ⟨hR.trans cap, hC.trans cap⟩

/-- The same operator estimate also holds at the published outward integer ceilings. -/
theorem LL20_operator_of_six (j : Fin 19) {blocks : List (List ℕ)}
    (pass : acceptsLL20Anchor j blocks = true) {p : ℕ} [Fact p.Prime]
    (w : WeilBound (ZMod p)) (four : FourCycleBound p) (hp : ((ll20Row j).1:ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) w
    let r := (Real.sqrt (p:ℝ))⁻¹
    let B := (ll20Row j).2.1*r^2 + (ll20Row j).2.2.1*r^3 + (ll20Row j).2.2.2*r^4
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL20 hne)‖ ≤ B ∧
      ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
        (Cx.nsKer (p := p) Root.LL20))‖ ≤ B := by
  intro hne r B
  have exactPrice := LL20_exact_operator_of_six j pass w four hp
  have round : ∀ (j : Fin 19) (i : Fin 3), LowInterpolation.cap .ll20 j (i.val+2) ≤ historicalCap20 j (i.val+2) := by decide +kernel
  have raised : (∑ k ∈ ({2,3,4}:Finset ℕ), (LowInterpolation.cap .ll20 j k : ℝ)*r^k) ≤ B := by
    apply le_trans (sum_le_sum (g:=fun k => (historicalCap20 j k:ℝ)*r^k) ?_)
    · dsimp only [B]
      apply le_of_eq
      norm_num [historicalCap20]
      ring
    · intro k hk
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by dsimp [r]; positivity) _)
      rcases (show k=2 ∨ k=3 ∨ k=4 by simpa using hk) with rfl | rfl | rfl
      exacts [(Rat.cast_le (K:=ℝ)).mpr (round j 0), (Rat.cast_le (K:=ℝ)).mpr (round j 1),
        (Rat.cast_le (K:=ℝ)).mpr (round j 2)]
  exact ⟨exactPrice.1.trans raised, exactPrice.2.trans raised⟩

/-- The disputed first LL20 nonstar contribution in the normalization of
the printed recipe, from the six integer allowances at its own anchor. -/
theorem LL20_first_nonstar_of_six {blocks : List (List ℕ)}
    (pass : acceptsLL20Anchor 2 blocks = true) {p : ℕ} [Fact p.Prime]
    (hp : firstBand ≤ p) (w : WeilBound (ZMod p)) (four : FourCycleBound p)
    (hne : (injLabellings (ZMod p) Root.LL20.G).Nonempty) :
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.nsKer (p:=p) Root.LL20))‖ ≤ (1/Real.sqrt p)*(1271455077/100000) := by
  have row : ll20Row 2 = ((firstBand:ℚ),8115338984,2190952854136268300,456729746003245596384651) :=
    by decide +kernel
  have hpR : ((ll20Row 2).1:ℝ) ≤ p := by
    simp only [row, Rat.cast_natCast]
    exact_mod_cast hp
  have h := (LL20_operator_of_six 2 pass w four hpR).2
  simp only [row, Rat.cast_ofNat] at h
  let r := (Real.sqrt (p:ℝ))⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hx : (0:ℝ) < firstBand := by norm_num [firstBand]
  have ht : r ≤ (rHi:ℝ) := by
    simpa only [r, one_div] using (one_div_le_one_div_of_le (Real.sqrt_pos.2 hx)
      (Real.sqrt_le_sqrt (by exact_mod_cast hp : (firstBand:ℝ) ≤ p))).trans firstBand_r_le
  have hu : 8115338984*r + 2190952854136268300*r^2 + 456729746003245596384651*r^3 ≤
      1271455077/100000 := calc
    _ ≤ 8115338984*(rHi:ℝ)+2190952854136268300*(rHi:ℝ)^2+456729746003245596384651*(rHi:ℝ)^3 := by gcongr
    _ ≤ _ := by norm_num [rHi]
  apply h.trans
  rw [one_div]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hu hr)

open RecordInduction.UpperPrime.RootFrame Coincidence.Ordered SpectralC

set_option maxRecDepth 20000 in
/-- The coincidence allowance in the disputed row follows from the signed
collision operator estimate at the first band for the actual LL20 graph. -/
theorem LL20_first_collision {p : ℕ} [Fact p.Prime] (hp : firstBand ≤ p)
    (hp3 : p%4=3) (w : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) Root.LL20.G).Nonempty) :
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.collKer (p:=p) Root.LL20))‖ ≤ (1/Real.sqrt p)*(18594/1000) := by
  have hstart : LowInterpolation.Band.start 0 ≤ p :=
    (by decide +kernel : LowInterpolation.Band.start 0 = firstBand).trans_le hp
  let q := LowChamber.q 0
  let C := Low.coeff .chamber q
  have hrate := LowChamber.rate 0 hstart
  have hc : (0:ℝ) ≤ (C:ℝ) := by
    exact_mod_cast (by decide +kernel : 0 ≤ Low.coeff .chamber (LowChamber.q 0))
  have cap : (C:ℝ)*(q:ℝ) ≤ 18594/1000 := by
    have h : Low.coeff .chamber (LowChamber.q 0) * LowChamber.q 0 ≤ 18594/1000 := by decide +kernel
    have hR := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at hR
    exact hR
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hlim : (C:ℝ)/(p:ℝ) ≤ (1/Real.sqrt p)*(18594/1000) := calc
    _ = ((C:ℝ)*rp p)*rp p := by rw [div_eq_mul_inv, ←rp_sq]; ring
    _ ≤ (18594/1000)*rp p := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hrate hc).trans cap) hr
    _ = _ := by rw [rp,one_div,mul_comm]
  have hnn : 0 ≤ (1/Real.sqrt (p:ℝ))*(18594/1000) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hnn
  apply kernelOpC_norm_le_of_real _ _ hnn
  intro v
  exact (Low.operator .chamber q hrate (LowChamber.count_price 0).1 (low_of_firstBand hp)
    hp3 w hne v).trans (mul_le_mul_of_nonneg_right hlim (norm_nonneg _))

open SecondOrder InfluenceGlue
open scoped InnerProductSpace

private theorem first_ceiling {r M z N C : ℝ} (hr : 0 < r) (ht : r ≤ (rHi:ℝ))
    (h0 : 0 ≤ M+N+C) (hm : M ≤ r*(312682963/100000)) (hz : z ≤ r^2*2359270230)
    (hn : N ≤ r*(1271455077/100000)) (hc : C ≤ r*(18594/1000)) :
    let g : ℝ := 1284688753069/100000000
    0 < 1-2*z-N-C ∧ 0 < 1-g*r ∧
      ((M+N+C)/(r*(1-2*z-N-C)))^2 / (1-g*r) < 252264338179839/1000000 := by
  intro g
  have ht0 := hr.le.trans ht
  have hd : 999034627/10^9 ≤ 1-2*z-N-C := calc
    _ ≤ 1-2*((rHi:ℝ)^2*2359270230)-(rHi:ℝ)*(1271455077/100000)-(rHi:ℝ)*(18594/1000) :=
      by norm_num [rHi]
    _ ≤ 1-2*(r^2*2359270230)-r*(1271455077/100000)-r*(18594/1000) := by gcongr
    _ ≤ _ := by linarith
  have hl : 999051931/10^9 ≤ 1-g*r := calc
    _ ≤ 1-g*(rHi:ℝ) := by norm_num [g,rHi]
    _ ≤ _ := by dsimp [g]; gcongr
  have hdpos := (by norm_num : (0:ℝ) < 999034627/10^9).trans_le hd
  have hlpos := (by norm_num : (0:ℝ) < 999051931/10^9).trans_le hl
  have hquot : (M+N+C)/(r*(1-2*z-N-C)) ≤ 158753/10 := by
    apply (div_le_iff₀ (mul_pos hr hdpos)).2
    calc
      _ ≤ r*(312682963/100000 + 1271455077/100000 + 18594/1000) := by linarith
      _ ≤ r*((158753/10)*(999034627/10^9)) := by gcongr; norm_num
      _ ≤ r*((158753/10)*(1-2*z-N-C)) := by gcongr
      _ = _ := by ring
  refine ⟨hdpos, hlpos, (div_lt_iff₀ hlpos).mpr ?_⟩
  have hs := pow_le_pow_left₀ (div_nonneg h0 (mul_pos hr hdpos).le) hquot 2
  exact (hs.trans_lt (by norm_num :
    (158753/10:ℝ)^2 < (252264338179839/1000000)*(999051931/10^9))).trans_le
      (mul_le_mul_of_nonneg_left hl (by norm_num))

/-- The exact positive constant read by Lean from the first LL20 line of
`certificates/root_caps/data/bands.txt`. -/
theorem LL20_first_stored_ceiling :
    (RecordInduction.UpperPrime.params 0 .root).B = 252264338179839/1000000 := by decide +kernel

/-- The two normalization gates and the corrected physical scalar at the first
LL20 price, including its spectral denominator and coincidence operator. -/
noncomputable def FirstRowBound {p : ℕ} [Fact p.Prime] (hp : firstBand ≤ p) (w : Target.Weil) : Prop :=
    let W := weilBound_of_target w p (ne_of_gt ((by decide +kernel : 2 < firstBand).trans_le hp))
    let hne := Root.LL20_low_nonempty (low_of_firstBand hp) W
    let r := 1/Real.sqrt p
    let N := ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.nsKer (p:=p) Root.LL20))‖
    let C := ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.collKer (p:=p) Root.LL20))‖
    let L := graphPinned W Root.LL20.halfGraph (Root.LL20.half_nonempty hne)
      (Root.LL20_low_graphCountError (low_of_firstBand hp))
    let e := l2Map (pinnedLaw L) (fun _ => 1)
    let H := l2Map (pinnedLaw L) (starFunction Root.LL20.Nset (starCoef (p:=p) Root.LL20))
    let M := ‖H - ⟪e,H⟫_ℝ • e‖
    let z := ‖⟪e,H⟫_ℝ‖
    let g : ℝ := 1284688753069/100000000
    0 < 1-2*z-N-C ∧ 0 < 1-g*r ∧
      ((M+N+C)/(r*(1-2*z-N-C)))^2 / (1-g*r) < 252264338179839/1000000

/-- The scalar expression in the corrected first LL20 row, with the
published spectral coefficient. The only finite certificate requested here
is a full physical LL20 witness stream passing the six first-anchor sums. -/
theorem LL20_first_cap_of_six {blocks : List (List ℕ)} (pass : acceptsLL20Anchor 2 blocks = true)
    {p : ℕ} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p%4=3) (w : Target.Weil)
    (moving : Target.MovingRoot) (four : FourCycleBound p) :
    FirstRowBound hp w := by
  unfold FirstRowBound
  intro W hne r N C L e H M z g
  have hs := LL20_first_star hp hp3 w moving (Root.LL20.half_nonempty hne)
    (Root.LL20_low_graphCountError (low_of_firstBand hp))
  have hx : (0:ℝ) < firstBand := by norm_num [firstBand]
  have hpR : (firstBand:ℝ) ≤ p := by exact_mod_cast hp
  have hr : 0 < r := by dsimp [r]; have := hx.trans_le hpR; positivity
  have ht := (one_div_le_one_div_of_le (Real.sqrt_pos.2 hx) (Real.sqrt_le_sqrt hpR)).trans firstBand_r_le
  exact first_ceiling hr ht (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    hs.1 hs.2 (LL20_first_nonstar_of_six pass hp W four hne) (LL20_first_collision hp hp3 W hne)

end Sarkozy.HistoricalHigh
