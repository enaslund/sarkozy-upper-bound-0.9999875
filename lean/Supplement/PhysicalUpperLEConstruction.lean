module

public import Supplement.PhysicalUpperLEPair
public import Supplement.PhysicalUpperLEInvariant

/-! The LE potentials at the physical primes, constructed with the split
Neumann estimate and translation averaging on the full half charts. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.LE
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.UpperComparison

variable {p : ℕ} [Fact p.Prime]

private theorem sum_average_rows (w : Half p → Half p → ℝ) (m : Half p → ℝ) (f g : Half p → ℝ)
    (hw : ∀ (c : ZMod p) x z, w (shift c x) (shift c z) = w x z)
    (hm : ∀ (c : ZMod p) x, m (shift c x) = m x)
    (hr : ∀ x, ∑ z, w x z * (1 + f x + g z) = m x) (x : Half p) :
    ∑ z, w x z * (1 + averaged f (center (coords x)) + averaged g (center (coords z))) = m x := by
  let u := FiniteLaw.uniform (ZMod p)
  have hc (c : ZMod p) : (∑ z, w x z * (1 + f (shift c x) + g (shift c z))) = m x := by
    have hh := hr (shift c x)
    rw [← (shift c).sum_comp (fun z => w (shift c x) z * (1 + f (shift c x) + g z))] at hh
    simpa only [hw,hm] using hh
  have hz (z : Half p) : w x z * (1 + averaged f (center (coords x)) + averaged g (center (coords z))) =
      u.expect (fun c => w x z * (1 + f (shift c x) + g (shift c z))) := by
    rw [FiniteLaw.expect_const_mul,FiniteLaw.expect_add,FiniteLaw.expect_add,FiniteLaw.expect_const,
      averaged_center_coords,averaged_center_coords]
  simp_rw [hz]
  rw [← FiniteLaw.expect_sum]
  exact (u.expect_congr hc).trans (u.expect_const _)

/-- The translated bounded functions on the actual soft pair give both old
marginal equations, with no choice of a translation-invariant solution required. -/
theorem physical_marginals (hne : (injLabellings (ZMod p) graph).Nonempty)
    (φ : Pattern) (j : Fin 4) (hZ : 0 < normalizer hne φ j) (m : FiniteLaw (Half p))
    (hm : ∀ (c : ZMod p) x, m.weight (shift c x) = m.weight x) (f g : Half p → ℝ)
    (hrow : ∀ x, ∑ z, (rawPair hne φ j hZ).weight (x,z) * (1 + f x + g z) = m.weight x)
    (hcol : ∀ z, ∑ x, (rawPair hne φ j hZ).weight (x,z) * (1 + f x + g z) = m.weight z) :
    (∀ x, ∑ z, weight hne φ j (averaged f) (averaged g) (splitLayers.symm (x,z)) = m.weight x) ∧
    (∀ z, ∑ x, weight hne φ j (averaged f) (averaged g) (splitLayers.symm (x,z)) = m.weight z) := by
  let ν := rawPair hne φ j hZ
  have hw (x z : Half p) : weight hne φ j (averaged f) (averaged g) (splitLayers.symm (x,z)) =
      ν.weight (x,z) * (1 + averaged f (center (coords x)) + averaged g (center (coords z))) := by
    have h := splitLayers.apply_symm_apply (x,z)
    have h₁ : half (splitLayers.symm (x,z)) 0 = x := congrArg Prod.fst h
    have h₂ : half (splitLayers.symm (x,z)) 1 = z := congrArg Prod.snd h
    dsimp only [weight]
    rw [h₁,h₂]
    change _ * (_ * _) = (_ * _) * _
    ring
  simp only [hw]
  constructor
  · exact sum_average_rows (fun x z => ν.weight (x,z)) m.weight f g (rawPair_shift hne φ j hZ) hm hrow
  · intro z
    have h := sum_average_rows (fun z x => ν.weight (x,z)) m.weight g f
      (fun c z x => rawPair_shift hne φ j hZ c x z) hm
      (fun z => by simpa only [add_right_comm (1:ℝ)] using hcol z) z
    simpa only [add_right_comm (1:ℝ) (averaged g _)] using h

variable {ι : Type} [Fintype ι] [DecidableEq ι] {pr : ι → ℕ} [∀ i, Fact (pr i).Prime]
  {hne : UpperNonempty pr} {φ : Pattern}

/-- Every square-affine change used in §26 acts on the canonical invariant
subspaces of the actual raw prime pair. In particular a bound on the
paper's invariant test functions suffices for the restricted contraction. -/
noncomputable def physicalSquareAffine (i : ι) (j : Fin 4)
    (hZ : 0 < normalizer (hne.one .L .E i) φ j) (a : ZMod (pr i))
    (ha : quadraticChar (ZMod (pr i)) a = 1) (c : ZMod (pr i)) :
    PairSymmetry (rawPair (hne.one .L .E i) φ j hZ) (oldMarginal hne i) where
  left := squareAffine a ha c
  right := squareAffine a ha c
  pair := rawPair_affine _ _ _ hZ a ha c
  old_left := oldMarginal_affine hne i a ha c
  old_right := oldMarginal_affine hne i a ha c

/-- The remaining analytic data for each of the four uncorrected physical
kernels. All corrected potentials and marginal equations are consequences. -/
structure PrimeRepairEstimates (hne : UpperNonempty pr) (φ : Pattern) where
  normalizer_pos : ∀ i j, 0 < normalizer (hne.one .L .E i) φ j
  estimates : ∀ i j, InvariantEstimates (rawPair (hne.one .L .E i) φ j (normalizer_pos i j)) (oldMarginal hne i)

/-- The physical LE record construction from scalar and operator bounds
before repair. The selected cap is the paper's split Neumann bound. -/
noncomputable def PrimeRepairEstimates.potentials (D : PrimeRepairEstimates hne φ) : Potentials hne φ := by
  classical
  choose f g hf hg hrow hcol using fun i j => (D.estimates i j).toNeumann.exists_repair
  let E i j := (D.estimates i j).toNeumann
  have he i j := physical_marginals (hne.one .L .E i) φ j (D.normalizer_pos i j) (oldMarginal hne i)
    (oldMarginal_shift hne i) (f i j) (g i j) (hrow i j) (hcol i j)
  exact { f := fun i j => averaged (f i j), g := fun i j => averaged (g i j)
          cap := fun i j => denseFN (E i j).N (E i j).U (E i j).K (E i j).ρ (E i j).e
          two_cap := fun i j => (E i j).gate
          f_bound := fun i j => averaged_bound (f i j) (hf i j)
          g_bound := fun i j => averaged_bound (g i j) (hg i j)
          row := fun i j => (he i j).1, col := fun i j => (he i j).2 }

end Sarkozy.RecordInduction.UpperRepair.LE
