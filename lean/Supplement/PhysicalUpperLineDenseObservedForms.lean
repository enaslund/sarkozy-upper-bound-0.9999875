module

public import Supplement.PhysicalUpperLineDensePrincipal

/-! The observed dense-merge star forms, with the four printed rebates.
Project both input adjoints onto visible and hidden features. The visible
pair uses the principal matrix norm; each other pair uses the full norm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.PartV
open Sarkozy.UpperComparison
open UpperPrime.ObservedBlocks
open UpperPrime.EL.Observed (Observable)

variable {p : ℕ} [Fact p.Prime] {J : Type*} [Fintype J]

private noncomputable def featureNorm (u : J → ZMod p → ℂ) := √(∑ a, l2sq (u a))

private theorem split_observed (V : J → Prop) [DecidablePred V]
    (M N : J → J → ℝ) (u z : J → ZMod p → ℂ) :
    blockForm M N u z =
      blockForm (principal V M) (principal V N) (keep V u) (keep V z) +
      blockForm M N (keep V u) (drop V z) +
      blockForm M N (drop V u) (keep V z) +
      blockForm M N (drop V u) (drop V z) := by
  have zphi : phiHat (0 : ZMod p → ℂ) = 0 := by funext t; simp [phiHat,gaussOp]
  have zl (t : ZMod p → ℂ) : ip 0 t = 0 := by simp [ip]
  have zr (t : ZMod p → ℂ) : ip t 0 = 0 := by simp [ip]
  simp only [blockForm_expand, ←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : V i <;> by_cases hj : V j <;> simp [principal,keep,drop,hi,hj,zphi,zl,zr]

private theorem projected_bound (V : J → Prop) [DecidablePred V]
    (hp3 : p % 4 = 3) (M N : J → J → ℝ) {k K a b x y : ℝ}
    (hk : 0 ≤ k) (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hvis : NormLe (matI (principal V M) (principal V N)) k)
    (hfull : NormLe (matI M N) K) (u z : J → ZMod p → ℂ) (hu : ∀ i, meanC (u i) = 0)
    (uv : featureNorm (keep V u) ≤ a*x) (uh : featureNorm (drop V u) ≤ b*x)
    (zv : featureNorm (keep V z) ≤ a*y) (zh : featureNorm (drop V z) ≤ b*y) :
    ‖blockForm M N u z‖ ≤ (k*a^2 + K*(2*a*b+b^2))*x*y := by
  have hp2 : p ≠ 2 := by omega
  have mz : meanC (0 : ZMod p → ℂ) = 0 := by simp [meanC]
  have hv i : meanC (keep V u i) = 0 := by unfold keep; split <;> first | exact hu i | exact mz
  have hh i : meanC (drop V u i) = 0 := by unfold drop; split <;> first | exact hu i | exact mz
  have term {c s t : ℝ} (A B : J → J → ℝ) (U Z : J → ZMod p → ℂ)
      (hc : 0 ≤ c) (hAB : NormLe (matI A B) c) (hU : ∀ i, meanC (U i) = 0)
      (hs : 0 ≤ s) (l : featureNorm U ≤ s*x) (r : featureNorm Z ≤ t*y) :
      ‖blockForm A B U Z‖ ≤ c*(s*x)*(t*y) :=
    (norm_blockForm_le hp2 hp3 A B hc hAB U Z hU).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left l hc) r (Real.sqrt_nonneg _) (by positivity))
  have first := term _ _ _ _ hk hvis hv ha uv zv
  have second := term _ _ _ _ hK hfull hv ha uv zh
  have third := term _ _ _ _ hK hfull hh hb uh zv
  have fourth := term _ _ _ _ hK hfull hh hb uh zh
  rw [split_observed V]
  have vv_vh := (norm_add_le _ _).trans (add_le_add first second)
  have with_hv := (norm_add_le _ _).trans (add_le_add vv_vh third)
  apply ((norm_add_le _ _).trans (add_le_add with_hv fourth)).trans_eq
  ring

private theorem projected_adjoints (v : Fin 3)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (hp : P3 ≤ p) (hp3 : p % 4 = 3)
    (w : WeilBound (ZMod p)) (g : (I → ZMod p) → ℂ) (hg : Observable observedSites g) :
    let q := (p : ℝ)⁻¹
    let Γ := frame (√q) q
    let h := hiddenSize (if isRL v then 210 else 126) (√q) q
    let μ := (halfLaw hn).weight
    let A := featAdj μ (dictionary v) g
    let x := √(∑ t, μ t*‖g t‖^2)
    featureNorm (keep (predicate v) A) ≤ √Γ*x ∧ featureNorm (drop (predicate v) A) ≤ h*x := by
  intro q Γ h μ A x
  have gr : 0 ≤ Γ := by
    change 0 ≤ frame _ _
    rw [←frame_price hp]
    have := gramPrice_nonnegative p
    positivity
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have lz : l2sq (0 : ZMod p → ℂ) = 0 := by simp [l2sq]
  have vis (i) : l2sq (keep (predicate v) A i) = if predicate v i then l2sq (A i) else 0 := by
    by_cases hi : predicate v i <;> simp [keep,hi,lz]
  have hid (i) : l2sq (drop (predicate v) A i) = if ¬predicate v i then l2sq (A i) else 0 := by
    by_cases hi : predicate v i <;> simp [drop,hi,lz]
  constructor
  · unfold featureNorm
    simp only [vis, ←sum_filter]
    rw [←Real.sqrt_mul gr]
    exact Real.sqrt_le_sqrt (visible_adjoint v hn hp hp3 w g)
  · unfold featureNorm
    simp only [hid, ←sum_filter]
    have z := Real.sqrt_le_sqrt (hidden_adjoint_sum v hn hp hp3 w g hg)
    change _ ≤ √(h^2 * _) at z
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0] at z
    exact z

/-- On functions observable on the first twelve labels, the symmetric and
skew physical forms save the published LR or RL rebate from the full cap. -/
theorem observed_forms (v : Fin 3)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (hp : P3 ≤ p) (hp3 : p % 4 = 3)
    (w : WeilBound (ZMod p)) (g f : (I → ZMod p) → ℂ)
    (hg : Observable observedSites g) (hf : Observable observedSites f) :
    let μ := (halfLaw hn).weight
    let size := fun t : (I → ZMod p) → ℂ => √(∑ x, μ x*‖t x‖^2)
    let K := mixtureStars (p:=p) (data v false)
    let price := fun sk => (cap v false sk : ℝ) - (rebate v sk : ℝ)
    ‖symBil μ (cent μ g) K (cent μ f)‖ ≤ rp p * price false * size g * size f ∧
    ‖skewBil μ (cent μ g) K (cent μ f)‖ ≤ rp p * price true * size g * size f := by
  intro μ size K price
  let q := (p : ℝ)⁻¹
  let Γ := frame (√q) q
  let n : ℕ := if isRL v then 210 else 126
  let h := hiddenSize n (√q) q
  let A := featAdj μ (dictionary v)
  have g0 : 0 ≤ Γ := by
    change 0 ≤ frame _ _
    rw [←frame_price hp]
    have := gramPrice_nonnegative p
    positivity
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have nonneg : ∀ (a : Fin 3) (vis sk : Bool), 0 ≤ cap a vis sk := by decide +kernel
  have x0 (t) : 0 ≤ size t := Real.sqrt_nonneg _
  obtain ⟨gv, gh⟩ := projected_adjoints v hn hp hp3 w g hg
  obtain ⟨fv, fh⟩ := projected_adjoints v hn hp hp3 w f hf
  have bound (sk : Bool) :
      let M := if sk then skewM (sparse0 v) else symM (sparse0 v)
      let N := if sk then symM (sparse1 v) else skewM (sparse1 v)
      ‖blockForm M N (A g) (A f)‖ ≤ price sk * size g * size f := by
    intro M N
    have fullNorm : NormLe (matI M N) (cap v false sk : ℝ) := by
      cases sk
      · exact (sparse_norms v).1
      · exact (sparse_norms v).2
    have zz := projected_bound (predicate v) hp3 M N
      (by exact_mod_cast nonneg v true sk) (by exact_mod_cast nonneg v false sk)
      (Real.sqrt_nonneg Γ) h0 (x0 g) (principal_norm v sk) fullNorm
      (A g) (A f) (meanC_featAdj μ _ g) gv gh fv fh
    have hn210 : n ≤ 210 := by dsimp only [n]; split <;> decide
    have rebate_bound := rebate_lt v sk p n hp hn210
    change (rebate v sk : ℝ) < (cap v false sk : ℝ) - Γ*(cap v true sk : ℝ) -
      (cap v false sk : ℝ)*(2*√Γ*h+h^2) at rebate_bound
    apply zz.trans
    apply mul_le_mul_of_nonneg_right _ (x0 f)
    apply mul_le_mul_of_nonneg_right _ (x0 g)
    rw [Real.sq_sqrt g0]
    dsimp only [price]
    linarith only [rebate_bound]
  have hp2 : p ≠ 2 := by omega
  have rate : 0 ≤ rp p := by unfold rp; positivity
  dsimp only [K]
  rw [sparse_kernel, symBil_factor hp2 hp3 μ (halfLaw hn).total (chart_affine hn),
    skewBil_factor hp2 hp3 μ (halfLaw hn).total (chart_affine hn)]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg rate, mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ rate
    simpa only [Bool.false_eq_true, ite_false, A, mul_assoc] using bound false
  · apply mul_le_mul_of_nonneg_left _ rate
    simpa only [ite_true, A, mul_assoc] using bound true

/-- Evaluate an emitted half-test on the eighteen-site labelling chart. -/
noncomputable def emittedTest (s : Bool) (φ : pattern (LineSwap.state s))
    (f : (reservedCut.Half → ZMod p) → ℂ) (x : I → ZMod p) : ℂ :=
  f (upHalf ((LineSwap.state s).1.pat φ.1) ((LineSwap.state s).2.pat φ.2)
    (fun o => x ((Equiv.ofBijective _ (chart s)).symm o)))

omit [Fact p.Prime] in
/-- Every test of the emitted half sees only the twelve observed sites. -/
theorem emittedTest_observable (s : Bool) (φ : pattern (LineSwap.state s))
    (f : (reservedCut.Half → ZMod p) → ℂ) : Observable observedSites (emittedTest s φ f) := by
  intro x y h
  apply congrArg f
  funext j
  let o := ((LineSwap.state s).1.pat φ.1 j.val.1, (LineSwap.state s).2.pat φ.2 j.val.2.1)
  let i := (Equiv.ofBijective _ (chart s)).symm o
  change x i = y i
  apply (h i _).symm
  apply mem_filter.mpr
  refine ⟨mem_univ _, (observed s φ i).mpr ⟨j.val.1, j.val.2.1, ?_⟩⟩
  exact (Equiv.ofBijective _ (chart s)).apply_symm_apply o

/-- At the dense-merge primes the induced half law exists by the Weil
labelling bound for the field graph. -/
theorem half_nonempty (s : Bool) (hp : P3 ≤ p) (w : WeilBound (ZMod p)) :
    (injLabellings (ZMod p) (G s)).Nonempty :=
  (PartVLaws.tailNonempty_explicit p w (PartVLaws.threshold_le_P3.trans (Nat.cast_le.mpr hp))).one _ _

/-- Both raw star prices on tests of the paper's actual emitted half. -/
theorem emitted_star_forms (v : Fin 3) (φ : pattern (LineSwap.state (isRL v)))
    (hp : P3 ≤ p) (hp3 : p % 4 = 3) (w : WeilBound (ZMod p))
    (F H : (reservedCut.Half → ZMod p) → ℂ) :
    let μ := (halfLaw (half_nonempty (isRL v) hp w)).weight
    let g := emittedTest (isRL v) φ F
    let f := emittedTest (isRL v) φ H
    let size := fun t : (I → ZMod p) → ℂ => √(∑ x, μ x*‖t x‖^2)
    let K := mixtureStars (p:=p) (data v false)
    let price := fun sk => (cap v false sk : ℝ) - (rebate v sk : ℝ)
    ‖symBil μ (cent μ g) K (cent μ f)‖ ≤ rp p * price false * size g * size f ∧
    ‖skewBil μ (cent μ g) K (cent μ f)‖ ≤ rp p * price true * size g * size f :=
  observed_forms v (half_nonempty (isRL v) hp w) hp hp3 w _ _
    (emittedTest_observable _ φ F) (emittedTest_observable _ φ H)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
