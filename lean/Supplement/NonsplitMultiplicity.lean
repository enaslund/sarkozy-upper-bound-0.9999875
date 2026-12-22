module

public import Supplement.NonsplitIndex

/-! A projectivity without rational fixed points belongs to at most two of the
indexed tori. The possible quadratic basis elements solve its eigenline
equation, whose leading coefficient is nonzero in the chart at infinity. -/

@[expose] public section

namespace Sarkozy.DLK
open Finset Sarkozy.Target
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "K" => GaloisField p 2
local notation "Γ" => ProjectiveGroup p
local notation "ι" => algebraMap k K
noncomputable local instance multiplicityFieldFintype : Fintype K := Fintype.ofFinite _
attribute [local instance] torusFintype
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

private theorem nonsplit_injective (α : MovingBasis p) :
    Function.Injective (nonsplitClass α.val α.property) := by
  intro s t h
  let e := normOneLineEquiv (quadratic_rank p) α.val α.property
  have he := congrArg (fun g : Γ => g.val none) h
  change e.symm (s * e none) = e.symm (t * e none) at he
  exact mul_right_cancel (e.symm.injective he)

private theorem lifts_scalar (A M : PlaneAut p) (h : projectiveLinearAction p A = projectiveLinearAction p M) :
    ∃ u : kˣ, ∀ v, A v = (u : k) • M v := by
  have he : projectiveLinearAction p (A * M⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨u,hu⟩ := (projectiveLinearAction_eq_one_iff _).mp he
  exact ⟨u, fun v => by simpa using hu (M v)⟩

/-- In the basis (1,α), the two columns of a nonsplit projectivity have
field coordinates in the ratio α, since its lift acts by multiplication. -/
private theorem column_ratio (A : PlaneAut p) (z : MovingBasis p × NontrivialTorus p)
    (he : projectiveLinearAction p A = (indexedNonsplit z).val) :
    ι (A (0,1)).1 + ι (A (0,1)).2 * z.1.val =
      (ι (A (1,0)).1 + ι (A (1,0)).2 * z.1.val) * z.1.val := by
  rcases z with ⟨⟨α,ha⟩,⟨s,_⟩⟩
  obtain ⟨ξ,rfl⟩ := frobeniusRatio_surjective (quadratic_rank p) s
  let B := quadraticCoordEquiv (quadratic_rank p) α ha
  let M := quadraticMultiplication (quadratic_rank p) α ha ξ
  obtain ⟨u,hu⟩ := lifts_scalar A M (he.trans (quadraticMultiplication_projective _ _ _ _).symm)
  have col (v : k × k) : B (A v) = ι (u : k) * ((ξ : K) * B v) := by
    rw [hu, map_smul, Algebra.smul_def]
    change _ * B (B.symm ((ξ : K) * B v)) = _
    rw [B.apply_symm_apply]
  change B (A (0,1)) = B (A (1,0)) * α
  rw [col, col]
  have h₁ : B (1,0) = 1 := by change ι 1 + ι 0 * α = 1; simp
  have h₂ : B (0,1) = α := by change ι 0 + ι 1 * α = α; simp
  rw [h₁,h₂,mul_one,mul_assoc]

private theorem same_basis {z w : MovingBasis p × NontrivialTorus p}
    (h : indexedNonsplit z = indexedNonsplit w) (ha : z.1.val = w.1.val) : z = w := by
  obtain ⟨α,s⟩ := z
  obtain ⟨β,t⟩ := w
  obtain rfl : α = β := Subtype.ext ha
  exact Prod.ext rfl (Subtype.ext (nonsplit_injective α h))

/-- A quadratic with nonzero leading coefficient cannot have three distinct
roots. Written in the two-column form used by the projective lift. -/
private theorem column_roots {a b c d x y z : K} (hc : c ≠ 0)
    (hx : b + d*x = (a+c*x)*x) (hy : b + d*y = (a+c*y)*y)
    (hz : b + d*z = (a+c*z)*z) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  have line {v : K} (hv : b + d*v = (a+c*v)*v) (hne : x ≠ v) :
      c*(x+v) + a - d = 0 := by
    have h : (x-v)*(c*(x+v) + a - d) = 0 := by linear_combination hv - hx
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have h : c * (y-z) = 0 := by linear_combination line hy hxy - line hz hxz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)

/-- The indexed nonsplit family has multiplicity at most two everywhere,
including the nonsplit involution. -/
theorem nonsplit_fiber_le_two (g : Γ) :
    (univ.filter (fun z : MovingBasis p × NontrivialTorus p => indexedNonsplit z = g)).card ≤ 2 := by
  classical
  by_contra! hmany
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp hmany
  have X := (mem_filter.mp hx).2
  have Y := (mem_filter.mp hy).2
  have Z := (mem_filter.mp hz).2
  obtain ⟨A,hA⟩ := g.property
  have ratio (w : MovingBasis p × NontrivialTorus p) (hw : indexedNonsplit w = g) :=
    column_ratio A w (hA.trans (congrArg Subtype.val hw.symm))
  have hc : ι (A (1,0)).2 ≠ 0 := by
    intro h
    have h₀ := (map_eq_zero ι).mp h
    have hfix : g.val none = none := by
      rw [← hA]
      change linePoint (A (1,0)) = none
      simp [linePoint, h₀]
    have hn : fixedLines (indexedNonsplit x).val = ∅ :=
      fixedLines_nonsplit _ _ _ x.2.property
    have hm : none ∈ fixedLines (indexedNonsplit x).val := mem_filter.mpr ⟨mem_univ _, X ▸ hfix⟩
    simp [hn] at hm
  have neq {v w : MovingBasis p × NontrivialTorus p} (hv : indexedNonsplit v = g)
      (hw : indexedNonsplit w = g) (hne : v ≠ w) : v.1.val ≠ w.1.val :=
    fun he => hne (same_basis (hv.trans hw.symm) he)
  exact (neq Y Z hyz) (column_roots hc (ratio x X) (ratio y Y) (ratio z Z)
    (neq X Y hxy) (neq X Z hxz))

end Sarkozy.DLK
