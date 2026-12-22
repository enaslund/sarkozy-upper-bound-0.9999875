module

public import Supplement.PhysicalUpperRecords
public import Sarkozy.UpperComparison.LEMixture

/-! Convex mixtures of two-layer laws and their signed forms on observed tests.
The LE construction mixes the four laws at each prime before taking the block tensor product. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperRepair

open Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.Structured Sarkozy.Recentering Sarkozy.Labellings

variable {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)

/-- Mixing is performed on the full law before projection to the two marginals or emission. -/
noncomputable def layerMixture {Y : Type*} [Fintype Y] (laws : J → FiniteLaw Y) : FiniteLaw Y where
  weight y := ∑ j, w j * (laws j).weight y
  nonneg y := sum_nonneg fun j _ => mul_nonneg (hw j) ((laws j).nonneg y)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, FiniteLaw.total, mul_one, hs]

theorem mixture_support {Y : Type*} [Fintype Y] (laws : J → FiniteLaw Y) {y : Y}
    (hy : (layerMixture w hw hs laws).weight y ≠ 0) : ∃ j, (laws j).weight y ≠ 0 := by
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hy
  exact ⟨j, (mul_ne_zero_iff.mp hj).2⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i, Fact (pr i).Prime]
  (hne : UpperNonempty pr) (t : PType × PType)

abbrev layerLabels := t.1.field.Obj × t.2.field.Obj × Fin 2 → BlockLabel pr

theorem mixture_density (laws : J → FiniteLaw (layerLabels pr t)) (x) :
    pairDensity (layerMixture w hw hs laws) (recHalf pr hne t) x =
      ∑ j, w j * pairDensity (laws j) (recHalf pr hne t) x := by
  unfold pairDensity pairWeight
  simp only [layerMixture, mul_div_assoc', ← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split
  · rfl
  · simp only [mul_zero, sum_const_zero]

/-- Signed cancellation between components survives passing from the actual
mixture law to its centred change form. -/
theorem mixture_form (laws : J → FiniteLaw (layerLabels pr t)) (f g) :
    recChangeForm pr hne t (layerMixture w hw hs laws) f g =
      ∑ j, w j * recChangeForm pr hne t (laws j) f g := by
  have e : pairDensity (layerMixture w hw hs laws) (recHalf pr hne t) =
      fun x => ∑ j, w j * pairDensity (laws j) (recHalf pr hne t) x :=
    funext (mixture_density w hw hs pr hne t laws)
  simp only [recChangeForm, centredForm, e, kform_wsum, mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]

variable {pr hne t} {r : ℝ} {φ : pattern t}

/-- Construct a changing record from component laws and bounds on their
signed combined form, with no triangle-inequality loss between components. -/
noncomputable def Layer.mix (D : J → LayerLaw pr hne t φ) (Cs Ca : ℝ)
    (hS : ∀ f g, |((∑ j, w j * observedForm pr hne φ (D j).law f g) +
        (∑ j, w j * observedForm pr hne φ (D j).law g f)) / 2| ≤
      Cs * r * observedNorm pr hne φ f * observedNorm pr hne φ g)
    (hA : ∀ f g, |((∑ j, w j * observedForm pr hne φ (D j).law f g) -
        (∑ j, w j * observedForm pr hne φ (D j).law g f)) / 2| ≤
      Ca * r * observedNorm pr hne φ f * observedNorm pr hne φ g) :
    Layer pr hne r t φ Cs Ca where
  law := layerMixture w hw hs (fun j => (D j).law)
  support y hy := by
    obtain ⟨j, hj⟩ := mixture_support w hw hs _ hy
    exact (D j).support y hj
  supported_queries y hy := by
    obtain ⟨j, hj⟩ := mixture_support w hw hs _ hy
    exact (D j).supported_queries y hj
  translate c y := sum_congr rfl fun j _ => congrArg (w j * ·) ((D j).translate c y)
  sym f g := by simpa only [observedForm, mixture_form] using hS f g
  skew f g := by simpa only [observedForm, mixture_form] using hA f g

/-- A single-prime repair component. Each of its layers is a feasible labelling
of the one-layer graph used by the original half law. -/
structure PrimeLayerLaw (p : ℕ) [Fact p.Prime] (t : PType × PType) (φ : pattern t) where
  law : FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → ZMod p)
  feasible : ∀ y, law.weight y ≠ 0 → ∀ k : Fin 2,
    (fun o : t.1.field.Obj × t.2.field.Obj × Fin 1 => y (o.1, o.2.1, k)) ∈
      injLabellings (ZMod p) (fieldGraph t.1.field t.2.field (Fin 1))
  queries : ∀ y, law.weight y ≠ 0 → ∀ j : Chamber, quadraticChar (ZMod p)
    (y (upEmission (t.1.pat φ.1) (t.2.pat φ.2) (queryTarget j)) -
      y (upEmission (t.1.pat φ.1) (t.2.pat φ.2) (querySource j))) = 1
  translate : ∀ c y, law.weight (fun v => y v + c) = law.weight y

variable (wP : ι → J → ℝ) (hwP : ∀ i j, 0 ≤ wP i j) (hsP : ∀ i, ∑ j, wP i j = 1)
  (D : ∀ i, J → PrimeLayerLaw (pr i) t φ)

/-- The LE replacement mixes its four component laws separately at each prime,
and then forms their tensor product over the primes of the block (§26, “Line × edge”).
The resulting law admits independent component choices at the different primes. -/
noncomputable def LayerLaw.ofPrimeMixtures : LayerLaw pr hne t φ := by
  let mix (i : ι) := layerMixture (wP i) (hwP i) (hsP i) (fun j => (D i j).law)
  let law := FiniteLaw.tensor mix
  have component (y : layerLabels pr t) (hy : law.weight y ≠ 0) (i : ι) :
      ∃ j, (D i j).law.weight (fun v => y v i) ≠ 0 := by
    rw [show law.weight y = ∏ k, (mix k).weight (fun v => y v k) from PartV.tensor_weight mix y] at hy
    exact mixture_support (wP i) (hwP i) (hsP i) _ (Finset.prod_ne_zero_iff.mp hy i (mem_univ i))
  refine ⟨law, ?_, ?_, ?_⟩
  · intro y hy
    have half (k : Fin 2) : (recHalf pr hne t).weight (layerOf y k) ≠ 0 := by
      let v := fun o : t.1.field.Obj × t.2.field.Obj × Fin 1 => y (o.1, o.2.1, k)
      let μ := blockGraphLaw pr (fieldGraph t.1.field t.2.field (Fin 1)) (hne.one _ _)
      have hv : μ.weight v ≠ 0 := by
        apply blockGraphLaw_weight_ne_zero_of
        intro i
        obtain ⟨j, hj⟩ := component y hy i
        exact (D i j).feasible _ hj k
      exact (lt_of_lt_of_le (lt_of_le_of_ne (μ.nonneg v) hv.symm)
        (le_map_weight μ (fun z (o : t.1.field.Obj × t.2.field.Obj) => z (o.1, o.2, 0)) v)).ne'
    exact ⟨half 0, half 1⟩
  · intro y hy q i
    obtain ⟨j, hj⟩ := component y hy i
    exact (D i j).queries _ hj q
  · intro c y
    change (FiniteLaw.tensor mix).weight _ = (FiniteLaw.tensor mix).weight _
    rw [PartV.tensor_weight, PartV.tensor_weight]
    apply prod_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => congrArg (wP i j * ·) ((D i j).translate (c i) (fun v => y v i))

theorem LayerLaw.ofPrimeMixtures_weight (y : layerLabels pr t) :
    (LayerLaw.ofPrimeMixtures (hne := hne) wP hwP hsP D).law.weight y =
      ∏ i, ∑ j, wP i j * (D i j).law.weight (fun v => y v i) :=
  PartV.tensor_weight _ _

/-- The four LE weights in the component order of Proposition 26's LE mixture.
Bands with indices 0 through 300 use vector II. The last nine use vector I. -/
def leWeight (k : Fin 310) : Fin 4 → ℚ :=
  if k.val < 301 then ![290450 / 1000000, 1 / 1000000, 233954 / 1000000, 475595 / 1000000]
  else ![1 / 5, 1 / 5, 1 / 10, 1 / 2]

theorem leWeight_nonneg (k : Fin 310) (j : Fin 4) : 0 ≤ leWeight k j := by
  unfold leWeight
  split <;> fin_cases j <;> norm_num

theorem leWeight_sum (k : Fin 310) : ∑ j, leWeight k j = 1 := by
  unfold leWeight
  split <;> norm_num [Fin.sum_univ_four]

/-- The four prime-local component laws are supplied in the paper's order.
The band fixes their exact probabilities at every prime of the block. -/
noncomputable def LayerLaw.paperLE (k : Fin 310) (D : ∀ i, Fin 4 → PrimeLayerLaw (pr i) t φ) :
    LayerLaw pr hne t φ :=
  LayerLaw.ofPrimeMixtures (hne := hne) (fun _ j => (leWeight k j : ℝ))
    (fun _ j => by exact_mod_cast leWeight_nonneg k j)
    (fun _ => by exact_mod_cast leWeight_sum k) D

end Sarkozy.RecordInduction.UpperRepair
