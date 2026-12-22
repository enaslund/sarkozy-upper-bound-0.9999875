module

public import Supplement.PhysicalUpperLERecords
public import Sarkozy.F7Repair.Law

/-! The raw softened LE law on a pair of complete prime half charts. A
simultaneous translation preserves this pair law and the original marginal. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.LE
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.PartVRecords

variable {p : ℕ} [Fact p.Prime]

/-- The inverse of the numbering of the 18 vertices in the half chart. -/
noncomputable def fromCoords (x : Vec p) : Half p := fun v => x (chart (v.1,v.2.1))

omit [Fact p.Prime] in
theorem fromCoords_coords (x : Half p) : fromCoords (coords x) = x := by
  funext ⟨a,b,k⟩
  fin_cases k
  simp [fromCoords,coords]

noncomputable def shift {V : Type} (c : ZMod p) : (V → ZMod p) ≃ (V → ZMod p) where
  toFun x v := x v + c
  invFun x v := x v - c
  left_inv x := by funext v; simp
  right_inv x := by funext v; simp

variable (hne : (injLabellings (ZMod p) graph).Nonempty) (φ : Pattern) (j : Fin 4)

noncomputable def normalizer : ℝ := Zdense ((graphLaw graph hne).map coords) (softened φ j)

/-- The uncorrected softened pair, including the two graph-law factors. -/
noncomputable def rawPair (hZ : 0 < normalizer hne φ j) : FiniteLaw (Half p × Half p) where
  weight q := let μ := graphLaw graph hne
              μ.weight q.1 * μ.weight q.2 * Kdense (μ.map coords) (softened φ j) (coords q.1) (coords q.2)
  nonneg q := mul_nonneg (mul_nonneg ((graphLaw graph hne).nonneg _) ((graphLaw graph hne).nonneg _))
    (div_nonneg (Hdense_nonneg (softened_range φ j) _ _) hZ.le)
  total := by
    let μ := graphLaw graph hne
    let H := Hdense (F := ZMod p) (softened φ j)
    have hm (x : Vec p) : (μ.map coords).expect (H x) = μ.expect (fun z => H x (coords z)) :=
      FiniteLaw.expect_map μ coords (H x)
    have hmass : (μ.map coords).expect (fun x => (μ.map coords).expect (H x)) = normalizer hne φ j := by
      unfold normalizer Zdense FiniteLaw.expect
      simp only [Finset.mul_sum, mul_assoc]; rfl
    rw [FiniteLaw.expect_map] at hmass
    change μ.expect (fun x => (μ.map coords).expect (H (coords x))) = _ at hmass
    simp_rw [hm] at hmass
    simp only [FiniteLaw.expect,Finset.mul_sum] at hmass
    change ∑ q : Half p × Half p, μ.weight q.1 * μ.weight q.2 *
      (H (coords q.1) (coords q.2) / normalizer hne φ j) = 1
    rw [Fintype.sum_prod_type]
    simp only [← mul_div_assoc, ← sum_div]
    rw [← hmass]
    simp only [mul_assoc]
    exact div_self (by simpa only [mul_assoc] using hmass.trans_ne hZ.ne')

theorem rawPair_shift (hZ : 0 < normalizer hne φ j) (c : ZMod p) (x z : Half p) :
    (rawPair hne φ j hZ).weight (shift c x, shift c z) = (rawPair hne φ j hZ).weight (x,z) := by
  have h (w : Half p) : (graphLaw graph hne).weight (shift c w) = (graphLaw graph hne).weight w := by
    simpa only [shift, Equiv.coe_fn_mk, one_mul] using graphLaw_weight_affine' p graph hne (α:=1) (by simp) c w
  have hK (μ : FiniteLaw (Vec p)) (D : Fin 18 → Fin 18 → ℝ) (v w : Vec p) :
      Kdense μ D (fun i => v i+c) (fun i => w i+c) = Kdense μ D v w := by simp [Kdense,Hdense]
  let μ := graphLaw graph hne
  change μ.weight (shift c x) * μ.weight (shift c z) *
      Kdense (μ.map coords) (softened φ j) (fun i => coords x i+c) (fun i => coords z i+c) =
    μ.weight x * μ.weight z * Kdense (μ.map coords) (softened φ j) (coords x) (coords z)
  rw [h x,h z,hK]


variable {ι : Type} [Fintype ι] [DecidableEq ι] {pr : ι → ℕ} [∀ i, Fact (pr i).Prime]

omit [Fintype ι] [DecidableEq ι] in
theorem oldMarginal_shift (hB : UpperNonempty pr) (i : ι) (c : ZMod (pr i)) (x : Half (pr i)) :
    (oldMarginal hB i).weight (shift c x) = (oldMarginal hB i).weight x := by
  apply F7Repair.map_weight_equivariant _ (fun z : Labels (pr i) => half z 0) (shift c) (shift c) _ (fun _ => rfl) x
  intro z
  simpa only [shift,Equiv.coe_fn_mk,one_mul] using
    graphLaw_weight_affine' (pr i) (fieldGraph .L .E (Fin 2)) (hB.two .L .E i) (α:=1) (by simp) c z

/-- A square-affine change on every coordinate of a half (or of a full labeling). -/
noncomputable def squareAffine {V : Type} (a : ZMod p) (ha : quadraticChar (ZMod p) a = 1)
    (c : ZMod p) : (V → ZMod p) ≃ (V → ZMod p) :=
  Equiv.piCongrRight fun _ => affineMap a (ne_zero_of_quadraticChar_eq_one ha) c

theorem rawPair_affine (hZ : 0 < normalizer hne φ j) (a : ZMod p)
    (ha : quadraticChar (ZMod p) a = 1) (c : ZMod p) (x z : Half p) :
    (rawPair hne φ j hZ).weight (squareAffine a ha c x,squareAffine a ha c z) =
      (rawPair hne φ j hZ).weight (x,z) := by
  let μ := graphLaw graph hne
  have hμ (w : Half p) : μ.weight (squareAffine a ha c w) = μ.weight w :=
    graphLaw_weight_affine' p graph hne ha c w
  have hK (D : Fin 18 → Fin 18 → ℝ) (v w : Vec p) : Kdense (μ.map coords) D
      (fun i => a*v i+c) (fun i => a*w i+c) = Kdense (μ.map coords) D v w := by
    have h0 := ne_zero_of_quadraticChar_eq_one ha
    have he (v w : ZMod p) : a*v+c = a*w+c ↔ v=w := by simp [h0]
    have hd (v w : ZMod p) : quadraticChar (ZMod p) ((a*w+c)-(a*v+c)) = quadraticChar (ZMod p) (w-v) := by
      rw [show (a*w+c)-(a*v+c)=a*(w-v) by ring,map_mul,ha,one_mul]
    simp only [Kdense,Hdense,ne_eq,he,hd]
  change μ.weight (squareAffine a ha c x) * μ.weight (squareAffine a ha c z) *
      Kdense (μ.map coords) (softened φ j) (fun i => a*coords x i+c) (fun i => a*coords z i+c) =
    μ.weight x * μ.weight z * Kdense (μ.map coords) (softened φ j) (coords x) (coords z)
  rw [hμ,hμ,hK]

omit [Fintype ι] [DecidableEq ι] in
theorem oldMarginal_affine (hB : UpperNonempty pr) (i : ι) (a : ZMod (pr i))
    (ha : quadraticChar (ZMod (pr i)) a = 1) (c : ZMod (pr i)) (x : Half (pr i)) :
    (oldMarginal hB i).weight (squareAffine a ha c x) = (oldMarginal hB i).weight x := by
  apply F7Repair.map_weight_equivariant _ (fun y : Labels (pr i) => half y 0)
    (squareAffine a ha c) (squareAffine a ha c) _ (fun _ => rfl) x
  exact graphLaw_weight_affine' (pr i) (fieldGraph .L .E (Fin 2)) (hB.two .L .E i) ha c

/-- Translation averaging a correction preserves the cap. -/
noncomputable def averaged (f : Half p → ℝ) (x : Vec p) : ℝ :=
  (FiniteLaw.uniform (ZMod p)).expect fun c => f (shift c (fromCoords x))

theorem averaged_bound (f : Half p → ℝ) {C : ℝ} (h : ∀ x, |f x| ≤ C) (w : Vec p) :
    |averaged f w| ≤ C := (FiniteLaw.uniform (ZMod p)).abs_expect_le_const fun _ => h _

/-- Evaluating at the anchored representative has the same translation average. -/
theorem averaged_center_coords (f : Half p → ℝ) (x : Half p) : averaged f (center (coords x)) =
    (FiniteLaw.uniform (ZMod p)).expect (fun c => f (shift c x)) := by
  let b := coords x 0
  have he (c : ZMod p) : shift c (fromCoords (center (coords x))) = shift (c - b) x := by
    funext v
    change fromCoords (coords x) v - b + c = x v + (c-b)
    rw [fromCoords_coords]; abel
  simp only [averaged,he,FiniteLaw.expect_uniform]
  congr 1
  exact (Equiv.subRight b).sum_comp (fun c => f (shift c x))

end Sarkozy.RecordInduction.UpperRepair.LE
