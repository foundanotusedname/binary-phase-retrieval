import Pilot.PhaseRecovery.Direct
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

open Finset
namespace PhaseRecovery.Direct
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

abbrev Tri (G : Type*) := G × G × G

def joint (a b : Tri G) : Tri G := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

def equalSums (A : Finset G) := (triples A ×ˢ triples A).filter fun p => ts p.1 = ts p.2

theorem joint_mem {U V : Finset G} {a b : Tri G} (ha : a ∈ triples U) (hb : b ∈ triples V)
    : joint a b ∈ triples (plus U V) := by
  have add {u v : G} (hu : u ∈ U) (hv : v ∈ V) : u+v ∈ plus U V :=
    mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩
  simp only [triples,mem_product,joint] at *
  exact ⟨add ha.1 hb.1,add ha.2.1 hb.2.1,add ha.2.2 hb.2.2⟩

omit [DecidableEq G] in
theorem joint_inj {U V : Finset G} (h : Unique U V) {a b c d : Tri G}
    (ha : a ∈ triples U) (hb : b ∈ triples V) (hc : c ∈ triples U) (hd : d ∈ triples V)
    (he : joint a b = joint c d) : a = c ∧ b = d := by
  have aux {u v x y : G} (hu : u ∈ U) (hv : v ∈ V) (hx : x ∈ U) (hy : y ∈ V)
      (he : u+v=x+y) : u=x ∧ v=y :=
    Prod.mk.inj (@h (u,v) (mem_product.mpr ⟨hu,hv⟩) (x,y) (mem_product.mpr ⟨hx,hy⟩) he)
  simp only [triples,mem_product,joint,Prod.mk.injEq] at ha hb hc hd he
  have h1 := aux ha.1 hb.1 hc.1 hd.1 he.1
  have h2 := aux ha.2.1 hb.2.1 hc.2.1 hd.2.1 he.2.1
  have h3 := aux ha.2.2 hb.2.2 hc.2.2 hd.2.2 he.2.2
  exact ⟨Prod.ext h1.1 (Prod.ext h2.1 h3.1),Prod.ext h1.2 (Prod.ext h2.2 h3.2)⟩

omit [DecidableEq G] in
theorem joint_sum (a b : Tri G) : ts (joint a b) = ts a + ts b := by
  unfold joint ts
  dsimp only
  abel

theorem energy_product {U V : Finset G} (h : Unique U V) :
    tripleEnergy U * tripleEnergy V ≤ tripleEnergy (plus U V) := by
  change (equalSums U).card * (equalSums V).card ≤ (equalSums (plus U V)).card
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (joint p.1.1 p.2.1,joint p.1.2 p.2.2))
  · rintro ⟨⟨a,c⟩,b,d⟩ hp
    simp only [equalSums,mem_product,mem_filter] at hp ⊢
    obtain ⟨⟨⟨ha,hc⟩,e⟩,⟨hb,hd⟩,f⟩ := hp
    exact ⟨⟨joint_mem ha hb,joint_mem hc hd⟩,by rw [joint_sum,joint_sum,e,f]⟩
  · rintro ⟨⟨a,c⟩,b,d⟩ hp ⟨⟨u,w⟩,v,z⟩ hq he
    simp only [equalSums,mem_product,mem_filter,mem_coe,Prod.mk.injEq] at hp hq he ⊢
    obtain ⟨⟨⟨ha,hc⟩,_⟩,⟨hb,hd⟩,_⟩ := hp
    obtain ⟨⟨⟨hu,hw⟩,_⟩,⟨hv,hz⟩,_⟩ := hq
    obtain ⟨e,f⟩ := joint_inj h ha hb hu hv he.1
    obtain ⟨g,k⟩ := joint_inj h hc hd hw hz he.2
    exact ⟨⟨e,g⟩,f,k⟩

noncomputable def diag3 (r : ℝ) := 6*r^3 - 9*r^2 + 4*r

theorem energy_real (X : Finset G) : (tripleEnergy X : ℝ) = M X + diag3 X.card := by
  have h := M_table X
  rw [← tripleEnergy_table] at h
  have hh : (M X:ℝ)+(6*(X.card:ℝ)^3+4*X.card) = tripleEnergy X + 9*(X.card:ℝ)^2 := by exact_mod_cast h
  unfold diag3
  linarith

theorem diag_lower {r : ℝ} (hr : 3 ≤ r) : (31/9)*r^3 ≤ diag3 r := by
  unfold diag3
  nlinarith only [show 0 ≤ (r-3)*r*(23*r-12) from mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)]

theorem product_lower {U V : Finset G} (h : Unique U V) (hn : ¬ Congruent (plus U V) (minus U V)) :
    diag3 U.card * diag3 V.card ≤ (M (plus U V):ℝ) + 6*((U.card:ℝ)*V.card)^3 := by
  obtain ⟨h1,h2⟩ := sizes_ge_three hn
  have hr : (3:ℝ) ≤ U.card := by exact_mod_cast h1
  have hs : (3:ℝ) ≤ V.card := by exact_mod_cast h2
  have hpos : 0 ≤ diag3 V.card := (show (0:ℝ) ≤ 31/9*(V.card:ℝ)^3 by positivity).trans (diag_lower hs)
  have he : (tripleEnergy U:ℝ)*tripleEnergy V ≤ tripleEnergy (plus U V) := by exact_mod_cast energy_product h
  have hb (X : Finset G) : diag3 X.card ≤ (tripleEnergy X:ℝ) := by
    rw [energy_real]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ((mul_le_mul (hb U) (hb V) hpos (Nat.cast_nonneg _)).trans he).trans ?_
  rw [energy_real,(size h).1,Nat.cast_mul]
  unfold diag3
  have hp : 1 ≤ (U.card:ℝ)*V.card := by nlinarith
  nlinarith only [hp,sq_nonneg ((U.card:ℝ)*V.card-1)]

theorem finite_44 {r s m : ℝ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (he : diag3 r * diag3 s ≤ m + 6*(r*s)^3) :
    44/3*(r*s)^3 ≤ m + 31*r^3*s^2 := by
  have hs' : 0 ≤ s := by linarith
  have hp : 0 ≤ diag3 s := (show 0 ≤ 31/9*s^3 by positivity).trans (diag_lower hs)
  have hh := mul_le_mul_of_nonneg_right (diag_lower hr) hp
  unfold diag3 at *
  have hr0 : 0 ≤ r := by linarith
  have hs0 : 0 ≤ s := by linarith
  nlinarith only [he,hh,show 0 ≤ r^3*s by positivity]

theorem finite_30 {r s m : ℝ} (hr : 3 ≤ r) (hs : 3 ≤ s)
    (he : diag3 r * diag3 s ≤ m + 6*(r*s)^3) :
    30*(r*s)^3 ≤ m + 54*r^3*s^2 + 54*r^2*s^3 := by
  have hr0 : 0 ≤ r := by linarith
  have hs0 : 0 ≤ s := by linarith

  have hq : 0 ≤ 6*r^3-9*r^2 := by nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg r)]
  have hh := mul_le_mul (show 6*r^3-9*r^2 ≤ diag3 r by unfold diag3; linarith)
    (show 6*s^3-9*s^2 ≤ diag3 s by unfold diag3; linarith)
    (show 0 ≤ 6*s^3-9*s^2 by nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg s)])
    (hq.trans (by unfold diag3; linarith))
  nlinarith only [he,hh,show 0 ≤ r^2*s^2 by positivity]

end PhaseRecovery.Direct
#print axioms PhaseRecovery.Direct.product_lower
#print axioms PhaseRecovery.Direct.finite_44
#print axioms PhaseRecovery.Direct.finite_30


