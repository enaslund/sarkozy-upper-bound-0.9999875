module

public import Supplement.PhysicalUpperSoftNineRawMoments
public import Supplement.PhysicalUpperSoftNineInvariantStars
public import Supplement.PhysicalUpperSoftNineFrameRounding

/-! Normalization on the physical half laws, including both marginal
defects and the translation-invariant centered form. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Labellings Sarkozy.SpectralD.StarMatrix Sarkozy.Extraction Sarkozy.SpectralC
open Sarkozy.Cuts Sarkozy.Recentering Sarkozy.UpperComparison Sarkozy.PartVRecords

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}
noncomputable abbrev channelH (D : Coeff) := Hdense (F:=ZMod p) (realMatrix D)

theorem new_mass_eq (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k)) :
    kmass (halfLaw hn) (channelH (new φ))=normalizer hn φ := by
  let read := fun x : HalfSpace p k => fun i => x (halfChart k i)
  let μ := graphLaw _ hn
  let H := channelH (p:=p) (new φ)
  have he : μ.map read=halfLaw hn := chart_law hn
  calc _ = (μ.map read).expect (fun x => (μ.map read).expect (H x)) := by rw [he]; rfl
       _ = μ.expect (fun x => μ.expect (fun y => H (read x) (read y))) := by
              rw [FiniteLaw.expect_map]
              exact μ.expect_congr fun x => FiniteLaw.expect_map μ read (H (read x))
       _ = ((graphLaw _ hn).product (graphLaw _ hn)).expect (rawKernel φ) := by
              rw [FiniteLaw.expect_product]
              exact μ.expect_congr fun x => μ.expect_congr fun y => (raw_chart φ x y).symm
       _ = _ := raw_mass hn φ

omit [Fact p.Prime] in
private theorem errors (hp : 2^47≤p) (prices : ℚ × ℚ × ℚ) (n : ℕ)
    (h : 0≤prices.1 ∧ prices.1≤24 ∧ 0≤prices.2.1 ∧ prices.2.1≤13 ∧ 0≤prices.2.2 ∧ n≤10000) :
    massError p prices n≤1/500000 ∧ 0≤ marginalError p prices n := by
  have x : (prices.1:ℝ)≤24 := by exact_mod_cast h.2.1
  have y : (prices.2.1:ℝ)≤13 := by exact_mod_cast h.2.2.2.1
  have t : 0≤(prices.2.2:ℝ) := by exact_mod_cast h.2.2.2.2.1
  have z : (n:ℝ)≤10000 := by exact_mod_cast h.2.2.2.2.2
  have r := Frame.radius hp
  have q := pow_le_pow_left₀ r.1 r.2 2
  rw [Sarkozy.SpectralD.rp_sq] at q
  constructor
  · unfold massError
    rw [div_eq_mul_inv]
    have q0 : 0≤(p:ℝ)⁻¹ := by positivity
    linarith only [mul_le_mul x q q0 (by norm_num),mul_le_mul y r.2 r.1 (by norm_num),mul_le_mul z q q0 (by norm_num)]
  · exact add_nonneg (mul_nonneg t r.1) (by positivity)

theorem channel_errors {p : ℕ} (hp : 2^47≤p) (k : Fin 3) (soft : Bool) :
    massError p (if soft then newTraceTable k else oldTraceTable k) (if soft then newRestPrice k else oldRestPrice k)≤1/500000 :=
  (errors hp _ _ (by cases soft <;> fin_cases k <;> decide +kernel)).1

private theorem row_normalized {X : Type*} [Fintype X] (μ : FiniteLaw X) (H : X → X → ℝ) {z d : ℝ}
    (hz : 0<z) (mass : kmass μ H=z) (b : nrm μ (center μ (rowFun μ H))≤d) :
    nrm μ (fun x => rowFun μ (fun x y => H x y/z) x-1)≤d/z := by
  have he : (fun x => rowFun μ (fun x y => H x y/z) x-1)=fun x => z⁻¹*center μ (rowFun μ H) x := by
    funext x
    change μ.expect (fun y => H x y/z)-1=z⁻¹*(μ.expect (H x)-kmass μ H)
    simp only [div_eq_mul_inv,FiniteLaw.expect_mul_const,mass]
    field_simp
  rw [he,nrm_smul,abs_of_nonneg (inv_nonneg.mpr hz.le)]
  exact (mul_le_mul_of_nonneg_left b (inv_nonneg.mpr hz.le)).trans_eq (by ring)

def NormalizedBounds (μ : FiniteLaw (I → ZMod p)) (D : Coeff) (prices : ℚ × ℚ × ℚ) (n : ℕ) : Prop :=
  let H := channelH (p:=p) D
  let z := kmass μ H
  1-massError p prices n≤z ∧ (499999/500000:ℝ)≤z ∧
  nrm μ (fun x => rowFun μ (fun x y => H x y/z) x-1) ≤ marginalError p prices n/(1-massError p prices n) ∧
  nrm μ (fun y => rowFun μ (fun y x => H x y/z) y-1) ≤ marginalError p prices n/(1-massError p prices n) ∧
  ∀ f g,ShiftInvariant f → ShiftInvariant g → μ.expect f=0 → μ.expect g=0 →
    |kernelForm μ μ (fun x y => H x y/z) f g| ≤ ((n/p:ℝ)/(1-massError p prices n))*nrm μ f*nrm μ g

private theorem normalized_of_moments (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (D : Coeff)
    (prices : ℚ × ℚ × ℚ) (n : ℕ) (m : RawMoments (halfLaw hn) D prices n)
    (bounds : massError p prices n≤1/500000 ∧ 0≤ marginalError p prices n)
    (rem : ∀ f g,|kernelForm (halfLaw hn) (halfLaw hn) (rest D) f g| ≤ (n/p:ℝ)*nrm (halfLaw hn) f*nrm (halfLaw hn) g) :
    NormalizedBounds (halfLaw hn) D prices n := by
  let μ := halfLaw hn
  let H := channelH (p:=p) D
  let z := kmass μ H
  have hm := (abs_le.mp m.1).1
  have hz : 1-massError p prices n≤z := by change _ ≤ z-1 at hm; linarith
  have he : 0<1-massError p prices n := by linarith only [bounds.1]
  have pos := he.trans_le hz
  have massT : kmass μ (fun y x => H x y)=z := by
    simp only [z,kmass_eq_kernelForm,kernelForm_transpose]
  have comp := div_le_div_of_nonneg_left bounds.2 he hz
  refine ⟨hz,by linarith only [hz,bounds.1],(row_normalized μ H pos rfl m.2.1).trans comp,
    (row_normalized μ _ pos massT m.2.2).trans comp,?_⟩
  intro f g hf hg hf0 hg0
  have eq : H=fun x y => 1+softStarPart (realMatrix D) x y+rest D x y := by
    funext x y
    exact (raw_expansion D x y).trans (by unfold rest; ring)
  rw [PositiveRoots.Layer.kernelForm_div_const,abs_div,abs_of_pos pos]
  have eqForm : kernelForm μ μ H f g=kernelForm μ μ (rest D) f g := by
    rw [eq,PositiveRoots.Layer.kernelForm_add_kernel,PositiveRoots.Layer.kernelForm_add_kernel,
      PositiveRoots.Layer.kernelForm_const_one,invariant_stars_zero hn _ hf hg hf0 hg0,hf0,zero_mul,zero_add,zero_add]
  rw [eqForm]
  have hnrm : 0≤(n/p:ℝ)*nrm μ f*nrm μ g := mul_nonneg (mul_nonneg (by positivity) (nrm_nonneg ..)) (nrm_nonneg ..)
  apply ((div_le_div_of_nonneg_right (rem f g) pos.le).trans (div_le_div_of_nonneg_left hnrm he hz)).trans_eq
  ring

theorem physical_normalized_bounds (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) :
    NormalizedBounds (halfLaw hn) (old k) (oldTraceTable k) (oldRestPrice k) ∧
      NormalizedBounds (halfLaw hn) (new φ) (newTraceTable k) (newRestPrice k) :=
  let m := physical_raw_moments hp h3 w h4 hn φ hc
  let r := physical_rest_prices hp h3 w h4 hn φ hc
  ⟨normalized_of_moments hn _ _ _ m.1 (errors hp _ _ (by fin_cases k <;> decide +kernel)) (fun f g => (r f g).1),
   normalized_of_moments hn _ _ _ m.2 (errors hp _ _ (by fin_cases k <;> decide +kernel)) (fun f g => (r f g).2)⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
