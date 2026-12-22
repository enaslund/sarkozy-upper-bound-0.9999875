module

public import Supplement.PhysicalUpperLEGeometry
public import Sarkozy.PartV.RootAffine

/-! The prime components of the LE mixture from the physical half graph,
the required cross edges, and the two dense-repair potentials. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.LE

open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.PartVRecords Sarkozy.UpperComparison

abbrev Half (p : ℕ) := ZMod 6 × Fin 3 × Fin 1 → ZMod p
abbrev Labels (p : ℕ) := ZMod 6 × Fin 3 × Fin 2 → ZMod p
abbrev Vec (p : ℕ) := Fin 18 → ZMod p
abbrev graph := fieldGraph .L .E (Fin 1)

variable {p : ℕ} [Fact p.Prime]

def half (y : Labels p) (k : Fin 2) : Half p := fun v => y (v.1,v.2.1,k)

noncomputable def coords (x : Half p) : Vec p :=
  fun i => x ((chart.symm i).1,(chart.symm i).2,0)

def center (x : Vec p) : Vec p := fun i => x i - x 0

/-- Every translation-invariant potential on the paper's full chart is
recovered exactly from its restriction to the representatives with first label zero. -/
theorem center_eq_of_invariant (f : Vec p → ℝ) (hf : ∀ (c : ZMod p) (x : Vec p), f (fun i => x i+c) = f x) (x : Vec p) :
    f (center x) = f x := by
  calc f (center x) = f (fun i => x i + (-x (0 : Fin 18))) :=
      congrArg f (funext fun i => sub_eq_add_neg (x i) (x 0))
    _ = f x := hf (-(x (0 : Fin 18))) x

variable (hne : (injLabellings (ZMod p) graph).Nonempty)

/-- The two-layer density relative to counting measure. The original half
graph law supplies each marginal factor; the normalized soft kernel is
multiplied by the additive correction of Proposition 26. -/
noncomputable def weight (φ : Pattern) (j : Fin 4) (f g : Vec p → ℝ) (y : Labels p) : ℝ :=
  let μ := graphLaw graph hne
  let x := coords (half y 0)
  let z := coords (half y 1)
  μ.weight (half y 0) * μ.weight (half y 1) *
    ((1 + f (center x) + g (center z)) * Kdense (μ.map coords) (softened φ j) x z)

theorem weight_nonneg (φ : Pattern) (j : Fin 4) (f g : Vec p → ℝ)
    (hpos : ∀ x z, 0 ≤ 1 + f (center x) + g (center z)) (y : Labels p) :
    0 ≤ weight hne φ j f g y := by
  let μ := graphLaw graph hne
  have hHD := Hdense_nonneg (F := ZMod p) (softened_range φ j)
  have hZ : 0 ≤ Zdense (μ.map coords) (softened φ j) :=
    sum_nonneg fun x _ => sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg ((μ.map coords).nonneg x) ((μ.map coords).nonneg z)) (hHD x z)
  exact mul_nonneg (mul_nonneg (μ.nonneg _) (μ.nonneg _))
    (mul_nonneg (hpos _ _) (div_nonneg (hHD _ _) hZ))

theorem weight_translate (φ : Pattern) (j : Fin 4) (f g : Vec p → ℝ) (c : ZMod p) (y : Labels p) :
    weight hne φ j f g (fun v => y v+c) = weight hne φ j f g y := by
  have hμ (x : Half p) : (graphLaw graph hne).weight (fun v => x v+c) = (graphLaw graph hne).weight x := by
    simpa only [one_mul] using graphLaw_weight_affine' p graph hne (α := 1) (by simp) c x
  have hc (x : Vec p) : center (fun i => x i+c) = center x := by funext i; simp [center]
  have hK (μ : FiniteLaw (Vec p)) (D : Fin 18 → Fin 18 → ℝ) (x z : Vec p) :
      Kdense μ D (fun i => x i+c) (fun i => z i+c) = Kdense μ D x z := by
    simp [Kdense,Hdense]
  dsimp only [weight]
  rw [show half (fun v => y v+c) 0 = (fun v => half y 0 v+c) from rfl,
    show half (fun v => y v+c) 1 = (fun v => half y 1 v+c) from rfl, hμ (half y 0), hμ (half y 1)]
  change _ * ((1 + f (center (fun i => coords (half y 0) i+c)) + g (center (fun i => coords (half y 1) i+c))) *
    Kdense _ _ (fun i => coords (half y 0) i+c) (fun i => coords (half y 1) i+c)) = _
  rw [hc,hc,hK]

theorem half_mem_of_weight (φ : Pattern) (j : Fin 4) (f g : Vec p → ℝ) (y : Labels p)
    (hy : weight hne φ j f g y ≠ 0) (k : Fin 2) :
    half y k ∈ injLabellings (ZMod p) graph := by
  have hm := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hy).1
  have h (a : Fin 2) (ha : (graphLaw graph hne).weight (half y a) ≠ 0) :
      half y a ∈ injLabellings (ZMod p) graph := by
    by_contra hh
    exact ha (by simp [graphLaw,hh])
  fin_cases k
  · exact h 0 hm.1
  · exact h 1 hm.2

theorem query_of_weight (φ : Pattern) (j : Fin 4) (f g : Vec p → ℝ) (y : Labels p)
    (hy : weight hne φ j f g y ≠ 0) (q : Chamber) :
    quadraticChar (ZMod p) (y (upEmission (PType.L.pat ()) (PType.R.pat φ) (queryTarget q)) -
      y (upEmission (PType.L.pat ()) (PType.R.pat φ) (querySource q))) = 1 := by
  let x := coords (half y 0)
  let z := coords (half y 1)
  have hK := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hy).2).2
  have hD : Hdense (softened φ j) x z ≠ 0 := by
    intro hh
    exact hK (by change Hdense (softened φ j) x z / _ = 0; rw [hh,zero_div])
  have h := Hdense_support_req matrix (edges φ) (beta j:ℝ) 1 hD (mem_edges φ q)
  simpa only [x,z,coords,half,Equiv.symm_apply_apply,source,target,upEmission,
    queryTarget,querySource,layerFin_one,layerFin_zero,PType.pat] using h

/-- The analytic input here is a positive, normalized dense repair. Its
feasible half support, six physical query conditions and translation
symmetry all follow from the indicated weight. -/
noncomputable def primeComponent (φ : Pattern) (j : Fin 4) (f g : Vec p → ℝ)
    (hpos : ∀ x z, 0 ≤ 1 + f (center x) + g (center z))
    (hmass : ∑ y, weight hne φ j f g y = 1) :
    PrimeLayerLaw p state ((),φ) where
  law := ⟨weight hne φ j f g, weight_nonneg hne φ j f g hpos, hmass⟩
  feasible := half_mem_of_weight hne φ j f g
  queries := query_of_weight hne φ j f g
  translate := weight_translate hne φ j f g

/-- Splitting the two layers is a bijection onto a pair of full half charts. -/
def splitLayers : Labels p ≃ Half p × Half p where
  toFun y := (half y 0,half y 1)
  invFun q v := if v.2.2 = 0 then q.1 (v.1,v.2.1,0) else q.2 (v.1,v.2.1,0)
  left_inv y := by
    funext ⟨a,b,k⟩
    fin_cases k <;> rfl
  right_inv := by
    rintro ⟨x,z⟩
    apply Prod.ext <;> funext ⟨a,b,k⟩ <;> fin_cases k <;> rfl

/-- An old-marginal row equation gives the unit mass needed by the prime
component. The analytic repair can supply it for the actual old two-layer
graph marginal. -/
theorem mass_of_rows (φ : Pattern) (j : Fin 4) (f g : Vec p → ℝ) (m₀ : FiniteLaw (Half p))
    (hrow : ∀ x, ∑ z, weight hne φ j f g (splitLayers.symm (x,z)) = m₀.weight x) :
    ∑ y, weight hne φ j f g y = 1 := by
  rw [← splitLayers.symm.sum_comp (weight hne φ j f g),Fintype.sum_prod_type]
  exact (sum_congr rfl fun x _ => hrow x).trans m₀.total

variable {ι : Type} [Fintype ι] [DecidableEq ι] {pr : ι → ℕ} [∀ i, Fact (pr i).Prime]
  (hneB : UpperNonempty pr)

/-- At a physical block the prime components use their distinct dense
softenings, the actual old marginal, and the mixture weights of its band. -/
noncomputable def blockLaw (k : Fin 310) (φ : Pattern) (f g : ∀ i, Fin 4 → Vec (pr i) → ℝ)
    (hpos : ∀ i j x z, 0 ≤ 1 + f i j (center x) + g i j (center z))
    (hrow : ∀ i j x, ∑ z, weight (hneB.one .L .E i) φ j (f i j) (g i j) (splitLayers.symm (x,z)) =
      ((graphLaw (fieldGraph .L .E (Fin 2)) (hneB.two .L .E i)).map (half · 0)).weight x) :
    LayerLaw pr hneB state ((),φ) :=
  LayerLaw.paperLE k (fun i j => primeComponent (hneB.one .L .E i) φ j (f i j) (g i j) (hpos i j)
    (mass_of_rows _ _ _ _ _ _ (hrow i j)))

end Sarkozy.RecordInduction.UpperRepair.LE
