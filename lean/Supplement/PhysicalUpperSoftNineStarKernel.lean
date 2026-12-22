module

public import Supplement.PhysicalUpperSoftNineDictionary
public import Supplement.PhysicalUpperSoftNinePhase
public import Supplement.PhysicalUpperSoftNineHalf

/-! Physical centered symmetric and skew forms of the difference of the old
and softened nine-label star kernels, on their shared sparse dictionary. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings
open scoped BigOperators

abbrev realCoeff (D : Coeff) (i j : I) : ℝ := D i j
abbrev dR (O N : Coeff) (i j : I) : ℝ := delta O N i j
abbrev lR (O N : Coeff) (i : I) (S : Finset I) : ℝ := leftQ O N i S
abbrev rR (O N : Coeff) (S : Finset I) (i : I) : ℝ := rightQ O N S i

private theorem outside (O N : Coeff) (S : Finset I) (h : S∈supports I) (hs : S∉dictionary O N) (i : I) :
    leftQ O N i S=0 ∧ rightQ O N S i=0 := by
  have hn : ¬((∏ j ∈ S,O i j)≠0 ∨ (∏ j ∈ S,N i j)≠0 ∨
      (∏ j ∈ S,O j i)≠0 ∨ (∏ j ∈ S,N j i)≠0) :=
    fun hi => hs (mem_filter.mpr ⟨h,i,hi⟩)
  push Not at hn
  simp [leftQ,rightQ,hn]

variable {p : ℕ} [Fact p.Prime]

noncomputable def difference (O N : Coeff) (x y : I → ZMod p) : ℝ :=
  softStarPart (realCoeff N) x y-softStarPart (realCoeff O) x y

theorem sparse_kernel (O N : Coeff) :
    difference (p:=p) O N = starPart (dR O N) (lR O N) (rR O N) (dictionary O N) := by
  funext x y
  rw [difference,softStarPart_eq,softStarPart_eq,starPart_sub]
  have hs : dictionary O N ⊆ supports I := filter_subset _ _
  have h := starPart_subset (p:=p) (dR O N) (lR O N) (rR O N) hs
    (fun i S hS h => by simp only [lR,(outside O N S hS h i).1,Rat.cast_zero])
    (fun S hS h i => by simp only [rR,(outside O N S hS h i).2,Rat.cast_zero]) x y
  rw [←h]
  have hd : (fun i j => realCoeff N i j-realCoeff O i j) = dR O N := by
    funext i j
    simp [dR,delta,realCoeff]
  have hl : (fun i S => softL (realCoeff N) i S-softL (realCoeff O) i S) = lR O N := by
    funext i S
    simp [lR,leftQ,softL,realCoeff]
  have hr : (fun S j => softR (realCoeff N) S j-softR (realCoeff O) S j) = rR O N := by
    funext S j
    simp [rR,rightQ,softR,realCoeff]
  rw [hd,hl,hr]

noncomputable abbrev sparse0 (O N : Coeff) := starM0 (lR O N) (rR O N) (dictionary O N)
noncomputable abbrev sparse1 (O N : Coeff) := starM1 (dR O N) (dictionary O N)

theorem sparse_norms (O N : Coeff) (a b : ℝ)
    (hs : NormLe (matI (symM (m0 O N)) (skewM (m1 O N))) a)
    (ha : NormLe (matI (skewM (m0 O N)) (symM (m1 O N))) b) :
    NormLe (matI (symM (sparse0 O N)) (skewM (sparse1 O N))) a ∧
    NormLe (matI (skewM (sparse0 O N)) (symM (sparse1 O N))) b := by
  have eq0 (i j : Feat I (dictionary O N)) :
      m0 O N (includeKey O N i) (includeKey O N j)=sparse0 O N i j := by
    cases i <;> cases j <;> rfl
  have eq1 (i j : Feat I (dictionary O N)) :
      m1 O N (includeKey O N i) (includeKey O N j)=sparse1 O N i j := by
    cases i <;> cases j <;> rfl
  have hs' := compressed_norm (includeKey O N) hs
  have ha' := compressed_norm (includeKey O N) ha
  have e (u v : Feat I (dictionary O N)) :
      matI (symM (m0 O N)) (skewM (m1 O N)) (includeKey O N u) (includeKey O N v) =
      matI (symM (sparse0 O N)) (skewM (sparse1 O N)) u v := by simp only [matI,symM,skewM,eq0,eq1]
  have e' (u v : Feat I (dictionary O N)) :
      matI (skewM (m0 O N)) (symM (m1 O N)) (includeKey O N u) (includeKey O N v) =
      matI (skewM (sparse0 O N)) (symM (sparse1 O N)) u v := by simp only [matI,symM,skewM,eq0,eq1]
  simpa only [e,e'] using And.intro hs' ha'

abbrev Synthesis (μ : FiniteLaw (I → ZMod p)) (D : Finset (Finset I)) (Γ : ℝ) : Prop :=
  ∀ h : Feat I D → ZMod p → ℂ, (∀ a,meanC (h a)=0) →
    ∑ x,μ.weight x*‖∑ a,kerMap (featKer D a) (h a) x‖^2 ≤ Γ*∑ a,l2sq (h a)

variable {k : Fin 3} (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)

/-- Apply the coefficient tests at the two Paley Fourier phases to the
centered form on the same half law that defines the raw physical density. -/
theorem forms (hp3 : p%4=3) (O N : Coeff) {a b : ℚ} {Γ : ℝ} (hs : 0<a) (ha : 0<b) (hg : 0≤Γ)
    (ct : ∀ sign,PSD.check (realTest O N a false sign)=true)
    (cs : ∀ sign,PSD.check (realTest O N b true sign)=true)
    (frame : Synthesis (halfLaw hn) (dictionary O N) Γ) (g f : (I → ZMod p) → ℂ) :
    let μ := (halfLaw hn).weight
    let v := fun t : (I → ZMod p) → ℂ => Real.sqrt (∑ x,μ x*‖t x‖^2)
    ‖symBil μ (cent μ g) (difference O N) (cent μ f)‖ ≤ rp p*(a:ℝ)*Γ*v g*v f ∧
    ‖skewBil μ (cent μ g) (difference O N) (cent μ f)‖ ≤ rp p*(b:ℝ)*Γ*v g*v f := by
  dsimp only
  rw [sparse_kernel]
  obtain ⟨s,t⟩ := sparse_norms O N _ _ (symmetric_of_checks O N a hs ct) (skew_of_checks O N b ha cs)
  have hp2 : p≠2 := by omega
  exact ⟨symBil_norm_le hp2 hp3 _ (halfLaw hn).nonneg (halfLaw hn).total (chart_affine hn) _ _ _ _
    (by exact_mod_cast hs.le) hg s frame g f,
    skewBil_norm_le hp2 hp3 _ (halfLaw hn).nonneg (halfLaw hn).total (chart_affine hn) _ _ _ _
    (by exact_mod_cast ha.le) hg t frame g f⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
