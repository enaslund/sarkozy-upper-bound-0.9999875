module

public import Supplement.PhysicalUpperLineDenseDictionary
public import Supplement.PhysicalUpperLineDenseHalf
public import Supplement.PhysicalUpperLineDenseKernel
public import Supplement.PhysicalUpperSoftNineDictionary

/-! The full dense signed star bounds on the actual LR and RL graph law.
Only the synthesis norm of its 198- or 282-element dictionary appears. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Sarkozy.Labellings
open scoped BigOperators
private theorem listed : ∀ v, (if isRL v then listingRL else listingLR).all (fun S => decide (2 ≤ S.card))=true := by decide +kernel

theorem dictionary_subset (v : Fin 3) : dictionary v ⊆ supports I := by
  intro S hS
  exact mem_filter.mpr ⟨mem_univ _,of_decide_eq_true
    (List.all_eq_true.mp (listed v) S (List.mem_toFinset.mp hS))⟩

private theorem outside (v : Fin 3) (i : I) (S : Finset I) (hS : S∈supports I) (h : S∉dictionary v) :
    leftQ (data v false) i S=0 ∧ rightQ (data v false) S i=0 := by
  have l := leaf_eq_zero_of_outside v false i S (mem_filter.mp hS).2 h
  have a := leaf_eq_zero_of_outside v true i S (mem_filter.mp hS).2 h
  rw [leaf_eq] at l a
  simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] at l a
  have z : (-1)^S.card*leftQ (data v false) i S=0 := by linarith
  exact ⟨(mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (by norm_num)),by linarith⟩

noncomputable abbrev dR (v : Fin 3) (i j : I) : ℝ := (data v false).delta i j
noncomputable abbrev lR (v : Fin 3) (i : I) (S : Finset I) : ℝ := leftQ (data v false) i S
noncomputable abbrev rR (v : Fin 3) (S : Finset I) (i : I) : ℝ := rightQ (data v false) S i
variable {p : ℕ} [Fact p.Prime]

theorem sparse_kernel (v : Fin 3) : mixtureStars (p:=p) (data v false) =
    starPart (dR v) (lR v) (rR v) (dictionary v) := by
  rw [mixture_kernel]
  funext x y
  exact starPart_subset (dR v) (lR v) (rR v) (dictionary_subset v)
    (fun i S hS h => by simp only [lR,(outside v i S hS h).1,Rat.cast_zero])
    (fun S hS h i => by simp only [rR,(outside v i S hS h).2,Rat.cast_zero]) x y

def includeKey (v : Fin 3) : Feat I (dictionary v) ↪ Feat I (supports I) :=
  Function.Embedding.sumMap (Function.Embedding.refl I)
    (Function.Embedding.subtypeMap (Function.Embedding.refl _) (dictionary_subset v))

noncomputable abbrev sparse0 (v : Fin 3) := starM0 (lR v) (rR v) (dictionary v)
noncomputable abbrev sparse1 (v : Fin 3) := starM1 (dR v) (dictionary v)

theorem sparse_norms (v : Fin 3) :
    NormLe (matI (symM (sparse0 v)) (skewM (sparse1 v))) (cap v false false:ℝ) ∧
    NormLe (matI (skewM (sparse0 v)) (symM (sparse1 v))) (cap v false true:ℝ) := by
  have hs := symmetric_norm v false
  have ha := skew_norm v false
  have eq0 (i j : Feat I (dictionary v)) :
      m0 (data v false) (includeKey v i) (includeKey v j)=sparse0 v i j := by
    cases i <;> cases j <;> rfl
  have eq1 (i j : Feat I (dictionary v)) :
      m1 (data v false) (includeKey v i) (includeKey v j)=sparse1 v i j := by
    cases i <;> cases j <;> rfl
  have hs' := Nine.Soft.Stars.compressed_norm (includeKey v) hs
  have ha' := Nine.Soft.Stars.compressed_norm (includeKey v) ha
  have e (u z : Feat I (dictionary v)) :
      matI (symM (m0 (data v false))) (skewM (m1 (data v false))) (includeKey v u) (includeKey v z) =
      matI (symM (sparse0 v)) (skewM (sparse1 v)) u z := by simp only [matI,symM,skewM,eq0,eq1]
  have e' (u z : Feat I (dictionary v)) :
      matI (skewM (m0 (data v false))) (symM (m1 (data v false))) (includeKey v u) (includeKey v z) =
      matI (skewM (sparse0 v)) (symM (sparse1 v)) u z := by simp only [matI,symM,skewM,eq0,eq1]
  simpa only [e,e'] using And.intro hs' ha'

/-- A synthesis price for the true induced half measure. -/
def Synthesis (μ : FiniteLaw (I→ZMod p)) (D : Finset (Finset I)) (Γ : ℝ) : Prop :=
  ∀ h : Feat I D → ZMod p → ℂ, (∀ a,meanC (h a)=0) →
    ∑ x,μ.weight x*‖∑ a,kerMap (featKer D a) (h a) x‖^2 ≤ Γ*∑ a,l2sq (h a)

theorem physical_forms (hp3 : p%4=3) (v : Fin 3)
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) {Γ : ℝ} (hg : 0≤Γ)
    (frame : Synthesis (halfLaw hn) (dictionary v) Γ) (g f : (I → ZMod p) → ℂ) :
    let μ := (halfLaw hn).weight
    let size := fun t : (I → ZMod p) → ℂ => Real.sqrt (∑ x,μ x*‖t x‖^2)
    let K := mixtureStars (p:=p) (data v false)
    ‖symBil μ (cent μ g) K (cent μ f)‖ ≤ rp p*(cap v false false:ℝ)*Γ*size g*size f ∧
    ‖skewBil μ (cent μ g) K (cent μ f)‖ ≤ rp p*(cap v false true:ℝ)*Γ*size g*size f := by
  dsimp only
  rw [sparse_kernel]
  obtain ⟨s,t⟩ := sparse_norms v
  have cap0 : ∀ (a : Fin 3) (b : Bool), 0≤cap a false b := by decide +kernel
  have hp2 : p≠2 := by omega
  exact ⟨symBil_norm_le hp2 hp3 _ (halfLaw hn).nonneg (halfLaw hn).total (chart_affine hn) _ _ _ _
    (by exact_mod_cast cap0 v false) hg s frame g f,
    skewBil_norm_le hp2 hp3 _ (halfLaw hn).nonneg (halfLaw hn).total (chart_affine hn) _ _ _ _
    (by exact_mod_cast cap0 v true) hg t frame g f⟩

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
