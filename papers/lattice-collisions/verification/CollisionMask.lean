import Std

namespace CollisionMask

/-- A signed coefficient table. We enumerate a product by ordered input pairs. -/
abbrev Term := Int × Int
abbrev Poly := List Term
def coeff (p : Poly) (k : Int) : Int := (p.map fun z => if z.1 = k then z.2 else 0).sum
def count (p : Poly) (k : Int) : Int := (p.map fun z => if z.1 = k then (1:Int) else 0).sum
def mass (p : Poly) : Int := (p.map fun z => z.2 * z.2).sum
def clip (p : Poly) (k : Int) : Int := (p.map fun z => if z.1 = k then z.2*z.2 else 0).sum
def mul (p q : Poly) : Poly := p.flatMap fun x => q.map fun y => (x.1+y.1,x.2*y.2)

theorem split_mass (p q : Poly) : mass (p ++ q) = mass p + mass q := by
  induction p with
  | nil => simp [mass]
  | cons x p ih =>
    simp only [mass, List.cons_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.add_assoc]

theorem row_mass (x : Term) (q : Poly) :
    mass (q.map fun y => (x.1+y.1,x.2*y.2)) = x.2*x.2 * mass q := by
  induction q with
  | nil => simp [mass]
  | cons y q ih =>
    simp only [mass,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Int.mul_add]
    congr 1
    ac_rfl

theorem mul_mass (p q : Poly) : mass (mul p q) = mass p * mass q := by
  induction p with
  | nil => simp [mul,mass]
  | cons x p ih =>
    change mass ((q.map fun y => (x.1+y.1,x.2*y.2)) ++ mul p q) =
        (x.2*x.2 + mass p) * mass q
    rw [split_mass,row_mass,ih,Int.add_mul]

theorem nonneg (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total x 0 with h|h
  · have hp := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hp
  · exact Int.mul_nonneg h h

theorem sum_sq (p : Poly) (k a b : Int) :
    0 ≤ a*a * clip p k - 2 * (a*b) * coeff p k + b*b * count p k := by
  induction p with
  | nil => simp [clip,coeff,count]
  | cons z p ih =>
    simp only [clip,coeff,count,List.map_cons,List.sum_cons] at ih ⊢
    by_cases h : z.1=k
    · simp only [h,if_true,Int.mul_add,Int.mul_one]
      have hz := nonneg (a*z.2-b)
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,
          show a*z.2*(a*z.2) = a*a*(z.2*z.2) by ac_rfl,
          show a*z.2*b = a*b*z.2 by ac_rfl,
          show b*(a*z.2) = a*b*z.2 by ac_rfl] at hz
      rw [Int.mul_assoc 2 (a*b) z.2]
      omega
    · simp only [if_neg h,Int.zero_add]; exact ih

theorem empty_bin (p : Poly) (k : Int) : 0 ≤ count p k ∧ (count p k = 0 → coeff p k = 0) := by
  induction p with
  | nil => simp [count,coeff]
  | cons z p ih =>
    simp only [count,coeff,List.map_cons,List.sum_cons] at ih ⊢
    split <;> omega

theorem bin (p : Poly) (k : Int) : coeff p k * coeff p k ≤ count p k * clip p k := by
  have hc := empty_bin p k
  by_cases h : count p k = 0
  · rw [hc.2 h,h]; simp
  have hz := sum_sq p k (count p k) (coeff p k)
  rw [Int.mul_assoc (count p k) (count p k),
      Int.mul_assoc 2, Int.mul_assoc (count p k), Int.mul_comm (coeff p k * coeff p k)] at hz
  apply Int.le_of_mul_le_mul_left _ (show 0 < count p k by omega)
  omega

theorem bin_nonneg (p : Poly) (k : Int) : 0 ≤ clip p k := by
  induction p with
  | nil => exact Int.le_refl _
  | cons z p ih =>
    simp only [clip,List.map_cons,List.sum_cons] at ih ⊢
    have := nonneg z.2
    split <;> omega

theorem weighted_one (K : List Int) (z : Term) (nd : K.Nodup) :
    (K.map (fun k => if z.1=k then z.2*z.2 else 0)).sum ≤ z.2*z.2 := by
  induction K with
  | nil => exact nonneg z.2
  | cons k K ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.sum_cons]
    by_cases h : z.1=k
    · have e : K.map (fun j => if z.1=j then z.2*z.2 else 0) = K.map (fun _ => (0:Int)) := by
        apply List.map_congr_left
        intro j hj
        rw [if_neg (show z.1 ≠ j from fun hj' => nd.1 (by rw [← h,hj']; exact hj))]
      have zz : (K.map fun _ => (0:Int)).sum = 0 := by
        clear nd e ih
        induction K with
        | nil => rfl
        | cons k K i => simp [i]
      rw [if_pos h,e,zz,Int.add_zero]
      exact Int.le_refl _
    · rw [if_neg h,Int.zero_add]; exact ih nd.2

theorem distrib (K : List Int) (f g : Int → Int) :
    (K.map fun k => f k + g k).sum = (K.map f).sum + (K.map g).sum := by
  induction K with
  | nil => rfl
  | cons k K ih => simp only [List.map_cons,List.sum_cons] at ih ⊢; omega

theorem sum_clip (K : List Int) (p : Poly) (nd : K.Nodup) : (K.map (clip p)).sum ≤ mass p := by
  induction p with
  | nil =>
    clear nd
    induction K with
    | nil => exact Int.le_refl _
    | cons k K ih => simpa [clip,mass] using ih
  | cons z p ih =>
    change (K.map fun k => (if z.1=k then z.2*z.2 else 0) + clip p k).sum ≤ z.2*z.2 + mass p
    rw [distrib]
    exact Int.add_le_add (weighted_one K z nd) ih

theorem sum_bound (K : List Int) (p : Poly) (c : Int) (h : ∀ k ∈ K, count p k ≤ c) :
    (K.map fun k => coeff p k * coeff p k).sum ≤ c * (K.map (clip p)).sum := by
  induction K with
  | nil => simp
  | cons k K ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Int.mul_add]
    apply Int.add_le_add _ (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact Int.le_trans (bin p k) (Int.mul_le_mul_of_nonneg_right (h k (by simp)) (bin_nonneg p k))

/-- The squared L2 estimate for distant masks. The cap counts actual ordered pairs. -/
theorem convolution_cost (K : List Int) (p q : Poly) (c : Int) (nd : K.Nodup) (hc : 0 ≤ c)
    (h : ∀ k ∈ K, count (mul p q) k ≤ c) :
    (K.map fun k => coeff (mul p q) k * coeff (mul p q) k).sum ≤ c * (mass p * mass q) := by
  rw [← mul_mass]
  exact Int.le_trans (sum_bound K _ c h) (Int.mul_le_mul_of_nonneg_left (sum_clip K _ nd) hc)

#print axioms split_mass
#print axioms row_mass
#print axioms mul_mass
#print axioms nonneg
#print axioms sum_sq
#print axioms empty_bin
#print axioms bin
#print axioms bin_nonneg
#print axioms weighted_one
#print axioms distrib
#print axioms sum_clip
#print axioms sum_bound
#print axioms convolution_cost
end CollisionMask
