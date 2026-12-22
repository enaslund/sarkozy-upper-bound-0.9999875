module

public import Supplement.PhysicalUpperSoftNineChannels
public import Supplement.PhysicalUpperSoftNineCollision
public import Supplement.PhysicalUpperSoftNineNonstars
public import Sarkozy.Cuts.Actual

/-! The normalizer and both centered marginals of the actual raw dense
kernel. The same bilinear remainder controls all three quantities. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Extraction Sarkozy.Labellings Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC
open Sarkozy.PartVRecords Sarkozy.UpperComparison Sarkozy.Cuts Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

noncomputable def rest (D : Coeff) (x y : I → ZMod p) := nonstarSum D x y-collisionPart D x y

private theorem sub_form {X : Type*} [Fintype X] (μ : FiniteLaw X) (J K : X → X → ℝ) (f g : X → ℝ) :
    kernelForm μ μ (fun x y => J x y-K x y) f g=kernelForm μ μ J f g-kernelForm μ μ K f g := by
  simp only [kernelForm,LinearMap.mk₂_apply,←Finset.sum_sub_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

private theorem rest_form {D : Coeff} (μ : FiniteLaw (I → ZMod p)) {a b : ℝ}
    (n : ∀ f g,|kernelForm μ μ (nonstarSum D) f g| ≤ a*nrm μ f*nrm μ g)
    (c : ∀ f g,|kernelForm μ μ (collisionPart D) f g| ≤ b*nrm μ f*nrm μ g) (f g : (I → ZMod p) → ℝ) :
    |kernelForm μ μ (rest D) f g| ≤ (a+b)*nrm μ f*nrm μ g := by
  unfold rest
  rw [sub_form]
  exact (abs_sub ..).trans ((add_le_add (n f g) (c f g)).trans_eq (by ring))

def oldRestPrice (k : Fin 3) := Grouped.oldPrice k+oldCollCap k+1
def newRestPrice (k : Fin 3) := Grouped.newPrice k+newCollCap k+1

theorem physical_rest_prices (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) (f g : (I → ZMod p) → ℝ) :
    |kernelForm (halfLaw hn) (halfLaw hn) (rest (old k)) f g| ≤ (oldRestPrice k/p:ℝ)*nrm (halfLaw hn) f*nrm (halfLaw hn) g ∧
    |kernelForm (halfLaw hn) (halfLaw hn) (rest (new φ)) f g| ≤ (newRestPrice k/p:ℝ)*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  have cn := physical_collision_prices hp h3 w hn φ hc
  have ns := Grouped.physical_nonstar_prices hp w h4 hn φ hc
  constructor
  · apply (rest_form _ (fun f g => (ns f g).1) (fun f g => (cn f g).1) f g).trans_eq
    simp only [oldRestPrice,Nat.cast_add,Nat.cast_one]
    ring
  · apply (rest_form _ (fun f g => (ns f g).2) (fun f g => (cn f g).2) f g).trans_eq
    simp only [newRestPrice,Nat.cast_add,Nat.cast_one]
    ring

noncomputable def massError (p : ℕ) (prices : ℚ × ℚ × ℚ) (n : ℕ) : ℝ :=
  (prices.1:ℝ)*(p:ℝ)⁻¹+(prices.2.1:ℝ)*rp p+n/p
noncomputable def marginalError (p : ℕ) (prices : ℚ × ℚ × ℚ) (n : ℕ) : ℝ :=
  (prices.2.2:ℝ)*rp p+n/p

private theorem row_split {X : Type*} [Fintype X] (μ : FiniteLaw X) (J K T : X → X → ℝ)
    (he : ∀ x y,T x y=1+J x y+K x y) :
    rowFun μ T=fun x => 1+rowFun μ J x+rowFun μ K x := by
  funext x
  simp only [rowFun,he,FiniteLaw.expect_add,FiniteLaw.expect_const]

private theorem row_centered_bound {X : Type*} [Fintype X] (μ : FiniteLaw X) (J K T : X → X → ℝ)
    (he : ∀ x y,T x y=1+J x y+K x y) {b a : ℝ}
    (hj : nrm μ (center μ (rowFun μ J))≤b) (hk : nrm μ (rowFun μ K)≤a) :
    nrm μ (center μ (rowFun μ T))≤b+a := by
  have eq : center μ (rowFun μ T)=fun x => center μ (rowFun μ J) x + center μ (rowFun μ K) x := by
    funext x
    simp only [row_split μ J K T he,center,FiniteLaw.expect_add,FiniteLaw.expect_const]
    ring
  rw [eq]
  exact (nrm_add_le ..).trans (add_le_add hj ((nrm_center_le ..).trans hk))

def RawMoments (μ : FiniteLaw (I → ZMod p)) (D : Coeff) (prices : ℚ × ℚ × ℚ) (n : ℕ) : Prop :=
  let H := Hdense (F:=ZMod p) (realMatrix D)
  |kmass μ H-1|≤ massError p prices n ∧
  nrm μ (center μ (rowFun μ H))≤ marginalError p prices n ∧
  nrm μ (center μ (rowFun μ (fun y x => H x y)))≤ marginalError p prices n

private theorem raw_moments (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (D : Coeff)
    (prices : ℚ × ℚ × ℚ) (n : ℕ) (hs : ChannelStarBounds hn D prices)
    (hr : ∀ f g,|kernelForm (halfLaw hn) (halfLaw hn) (rest D) f g|≤(n/p:ℝ)*nrm (halfLaw hn) f*nrm (halfLaw hn) g) :
    RawMoments (halfLaw hn) D prices n := by
  let μ := halfLaw hn
  let J := softStarPart (p:=p) (realMatrix D)
  let K := rest (p:=p) D
  let H := Hdense (F:=ZMod p) (realMatrix D)
  have eq (x y) : H x y=1+J x y+K x y := (raw_expansion D x y).trans (by dsimp [J,K,rest,realMatrix]; ring)
  have h0 : 0≤(n/p:ℝ) := by positivity
  have hk := hr (fun _ => 1) (fun _ => 1)
  rw [nrm_one,mul_one,mul_one,←kmass_eq_kernelForm] at hk
  refine ⟨?_,row_centered_bound μ J K H eq hs.2.1 (nrm_rowFun_le _ _ h0 hr),?_⟩
  · have e : kmass μ H-1=kmass μ J+kmass μ K := by
      simp only [kmass,row_split μ J K H eq,FiniteLaw.expect_add,FiniteLaw.expect_const]
      ring
    change |kmass μ H-1| ≤ _
    rw [e]
    exact (abs_add_le ..).trans (add_le_add hs.1 hk)
  · apply row_centered_bound μ (fun y x => J x y) (fun y x => K x y) (fun y x => H x y) (fun y x => eq x y) hs.2.2
    apply nrm_rowFun_le _ _ h0
    intro f g
    rw [kernelForm_transpose]
    exact (hr g f).trans_eq (by ring)

theorem physical_raw_moments (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty) (φ : Pat (st k))
    (hc : upperFate (ordinary (st k) φ)=.changed) :
    RawMoments (halfLaw hn) (old k) (oldTraceTable k) (oldRestPrice k) ∧
      RawMoments (halfLaw hn) (new φ) (newTraceTable k) (newRestPrice k) :=
  let hs := physical_channel_star_bounds hn h3 w φ hc
  let hr := physical_rest_prices hp h3 w h4 hn φ hc
  ⟨raw_moments hn _ _ _ hs.1 (fun f g => (hr f g).1),raw_moments hn _ _ _ hs.2 (fun f g => (hr f g).2)⟩

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
