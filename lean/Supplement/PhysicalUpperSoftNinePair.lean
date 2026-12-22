module

public import Supplement.PhysicalUpperSoftNineLaw
public import Supplement.PhysicalUpperRecordsMixture
public import Sarkozy.F7Repair.Law
public import Sarkozy.PartV.RootAffine

/-! The sixteen uncorrected soft laws on the prime chart. Their supports
satisfy all six projected queries and both sets of internal edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.F7Repair

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
abbrev HalfSpace (p : ℕ) (k : Fin 3) := V k (Fin 1) → ZMod p
noncomputable def rawKernel (φ : Pat (st k)) (z : HalfSpace p k × HalfSpace p k) :=
  Hdense (matrix k φ) (coordinates z.1) (coordinates z.2)

variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))

theorem raw_mass : ((graphLaw _ hn).product (graphLaw _ hn)).expect (rawKernel φ) = normalizer hn φ := by
  let μ := graphLaw _ hn
  let M := μ.map coordinates
  let H := Hdense (F:=ZMod p) (matrix k φ)
  have eq : M.expect (fun x => M.expect (H x)) = normalizer hn φ := by
    unfold normalizer Zdense FiniteLaw.expect
    simp only [mul_sum,mul_assoc]; rfl
  rw [FiniteLaw.expect_product,←eq,FiniteLaw.expect_map]
  apply μ.expect_congr
  intro x
  exact (FiniteLaw.expect_map μ coordinates (H (coordinates x))).symm

noncomputable def rawPair (w : Target.Weil) (hp : 2^47≤p) : FiniteLaw (HalfSpace p k × HalfSpace p k) :=
  tiltLaw ((graphLaw _ hn).product (graphLaw _ hn)) (rawKernel φ)
    (fun z => Hdense_nonneg (matrix_bounds k φ) (coordinates z.1) (coordinates z.2))
    (by rw [raw_mass]; exact normalizer_pos w hp hn φ)

theorem raw_weight (w : Target.Weil) (hp : 2^47≤p) (z : HalfSpace p k × HalfSpace p k) :
    (rawPair hn φ w hp).weight z =
      (graphLaw _ hn).weight z.1*(graphLaw _ hn).weight z.2*rawKernel φ z/normalizer hn φ := by
  change _/((graphLaw _ hn).product (graphLaw _ hn)).expect (rawKernel φ)=_
  rw [raw_mass]
  rfl

theorem raw_support (w : Target.Weil) (hp : 2^47≤p) (z : HalfSpace p k × HalfSpace p k)
    (hz : (rawPair hn φ w hp).weight z ≠ 0) :
    z.1 ∈ injLabellings (ZMod p) (G k (Fin 1)) ∧ z.2 ∈ injLabellings (ZMod p) (G k (Fin 1)) ∧
    ∀ ab ∈ queries (st k) φ, quadraticChar (ZMod p) (z.2 (slot ab.2 0)-z.1 (slot ab.1 0))=1 := by
  rw [raw_weight,div_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at hz
  refine ⟨(graphLaw_weight_ne_zero _ _ _).mp hz.1.1.1,(graphLaw_weight_ne_zero _ _ _).mp hz.1.1.2,?_⟩
  rintro ⟨a,b⟩ hab
  have ha := (coord k).apply_symm_apply a
  have hb := (coord k).apply_symm_apply b
  have eq : matrix k φ ((coord k).symm a) ((coord k).symm b)=1 := by simp [matrix,softenedEntry,hab]
  have h := Hdense_support (D:=matrix k φ) (x:=coordinates z.1) (y:=coordinates z.2) hz.1.2 eq
  simpa only [coordinates,ha,hb] using h

def merge (z : HalfSpace p k × HalfSpace p k) (v : V k (Fin 2)) : ZMod p :=
  if v.2.2=0 then z.1 (v.1,v.2.1,0) else z.2 (v.1,v.2.1,0)

theorem raw_shift (w : Target.Weil) (hp : 2^47≤p) (c : ZMod p) (x z : HalfSpace p k) :
    (rawPair hn φ w hp).weight (fun v => x v+c,fun v => z v+c) = (rawPair hn φ w hp).weight (x,z) := by
  have hw (a : HalfSpace p k) := graphLaw_weight_affine' p (G k (Fin 1)) hn (α:=1) (by simp) c a
  simp only [one_mul] at hw
  rw [raw_weight,raw_weight,hw x,hw z]
  have same {n : ℕ} (D : Fin n → Fin n → ℝ) (v u : Fin n → ZMod p) :
      Hdense D (fun i => v i+c) (fun i => u i+c)=Hdense D v u := by simp [Hdense]
  exact congrArg (fun h => (graphLaw _ hn).weight x*(graphLaw _ hn).weight z*h/normalizer hn φ)
    (same (matrix k φ) (coordinates x) (coordinates z))

noncomputable def rawComponent (w : Target.Weil) (hp : 2^47≤p) : PrimeLayerLaw p (st k) φ where
  law := (rawPair hn φ w hp).map merge
  feasible y hy l := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    obtain ⟨hx,hy,_⟩ := raw_support hn φ w hp z hz
    have e (f : HalfSpace p k) : (fun v : V k (Fin 1) => f (v.1,v.2.1,0))=f := by
      funext ⟨a,b,j⟩
      fin_cases j
      rfl
    fin_cases l
    · simpa [merge,e] using hx
    · simpa [merge,e] using hy
  queries y hy j := by
    obtain ⟨z,hz,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
    have q := (raw_support hn φ w hp z hz).2.2
      (projected (st k) φ (querySource j),projected (st k) φ (queryTarget j)) (mem_image_of_mem _ (mem_univ j))
    exact q
  translate c y := by
    let T : HalfSpace p k ≃ HalfSpace p k := Equiv.piCongrRight fun _ => Equiv.addRight c
    let E : (V k (Fin 2) → ZMod p) ≃ (V k (Fin 2) → ZMod p) := Equiv.piCongrRight fun _ => Equiv.addRight c
    exact map_weight_equivariant _ merge (T.prodCongr T) E (fun z => raw_shift hn φ w hp c z.1 z.2) (fun z => by
      funext v
      change (if v.2.2=0 then _+c else _+c)=(if v.2.2=0 then _ else _)+c
      split <;> rfl) y

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft
