import Std

namespace Mask

abbrev V := Int → Int
abbrev M := Int → Int → Int
def total (S : List Int) (f : V) : Int := (S.map f).sum
def dot (S : List Int) (x y : V) := total S (fun i => x i * y i)
def sq (S : List Int) (x : V) := dot S x x
def applyM (S : List Int) (Q : M) (x : V) : V := fun a => dot S (Q a) x
def gram (S : List Int) (Q : M) (i j : Int) := total S (fun a => Q a i * Q a j)

theorem congr_total (S : List Int) {f g : V} (h : ∀ x ∈ S, f x = g x) :
    total S f = total S g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_add (S : List Int) (f g : V) :
    total S (fun i => f i + g i) = total S f + total S g := by
  induction S with
  | nil => simp [total]
  | cons a S ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem total_scale (S : List Int) (c : Int) (f : V) :
    total S (fun i => c * f i) = c * total S f := by
  induction S with
  | nil => simp [total]
  | cons a S ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih]

theorem total_zero (S : List Int) : total S (fun _ => 0) = 0 := by
  induction S with
  | nil => rfl
  | cons a S ih => simpa [total] using ih

theorem delta (S : List Int) (a : Int) (v : Int) (nd : S.Nodup) (mem : a ∈ S) :
    total S (fun i => if a = i then v else 0) = v := by
  induction S with
  | nil => simp at mem
  | cons b S ih =>
    rw [List.nodup_cons] at nd
    by_cases ha : a = b
    · subst b
      have h0 : total S (fun i => if a = i then v else 0) = 0 := by
        apply Eq.trans _ (total_zero S)
        apply congr_total
        intro i hi
        rw [if_neg (show a ≠ i from fun h => nd.1 (h ▸ hi))]
      simp only [total,List.map_cons,List.sum_cons] at h0 ⊢
      simp [h0]
    · have h := ih nd.2 ((List.mem_cons.mp mem).resolve_left ha)
      simp only [total,List.map_cons,List.sum_cons] at h ⊢
      simp [h,ha]

theorem exchange (S T : List Int) (f : M) :
    total S (fun i => total T (f i)) = total T (fun a => total S (fun i => f i a)) := by
  induction S with
  | nil => change 0 = total T (fun _ => 0); rw [total_zero]
  | cons i S ih =>
    change total T (f i) + total S (fun j => total T (f j)) =
      total T (fun a => f i a + total S (fun j => f j a))
    rw [ih, total_add]

/-- Expansion of a matrix squared norm, with the two summation orders made explicit. -/
theorem expand (B Y : List Int) (R : M) (x : V) :
    sq Y (applyM B R x) = total B (fun i => total B (fun j =>
      (x i * x j) * gram Y R i j)) := by
  unfold sq dot applyM dot gram
  simp only [← total_scale]
  rw [exchange Y B (fun a i => (total B (fun j => R a j * x j)) * (R a i * x i))]
  apply congr_total
  intro i _
  rw [exchange B Y (fun j a => x i * x j * (R a i * R a j))]
  apply congr_total
  intro a _
  rw [Int.mul_comm, ← total_scale]
  apply congr_total
  intro j _
  ac_rfl

/-- The integer data represent the matrices Q and A Q after clearing denominators. -/
def Cert (B Y : List Int) (Q R : M) (a b : Int) (c : V) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, a * gram B Q i j + b * gram Y R i j = if i=j then c i else 0

theorem energy (B Y : List Int) (Q R : M) (a b : Int) (c x : V)
    (nd : B.Nodup) (h : Cert B Y Q R a b c) :
    a * sq B (applyM B Q x) + b * sq Y (applyM B R x) =
    total B (fun i => (x i * x i)*c i) := by
  rw [expand,expand]
  simp only [← total_scale, ← total_add]
  apply congr_total
  intro i hi
  rw [← delta B i (x i * x i * c i) nd hi]
  apply congr_total
  intro j hj
  rw [Int.mul_left_comm a, Int.mul_left_comm b, ← Int.mul_add, h i hi j hj]
  by_cases he : i=j
  · subst j; simp
  · simp [he]

/-- The two coordinates are real and imaginary parts in a common integer scale. -/
theorem unit_energy (B Y : List Int) (Q R : M) (a b s : Int) (c x y : V)
    (nd : B.Nodup) (h : Cert B Y Q R a b c) (hu : ∀ i ∈ B, x i*x i + y i*y i = s) :
    a * (sq B (applyM B Q x) + sq B (applyM B Q y)) +
    b * (sq Y (applyM B R x) + sq Y (applyM B R y)) = s * total B c := by
  have switch (r t u v : Int) : r + t + (u + v) = r + u + (t + v) := by omega
  rw [Int.mul_add, Int.mul_add b, switch, energy B Y Q R a b c x nd h,
      energy B Y Q R a b c y nd h, ← total_add, ← total_scale]
  apply congr_total
  intro i hi
  rw [← Int.add_mul,hu i hi]

/-- The integer numerator of the Laurent action v Q v* on a signal. -/
def act (B : List Int) (Q : M) (u : V) : V :=
  fun w => total B (fun a => total B (fun b => Q a b * u (w - (a-b))))

def lower (B : List Int) (Q : M) : Prop := ∀ a ∈ B, ∀ b ∈ B, a < b → Q a b = 0

def starts (u : V) (w : Int) := ∀ j, j < w → u j = 0

theorem leading (B : List Int) (Q : M) (u : V) (w j : Int) (hj : j ≤ w)
    (nd : B.Nodup) (ht : lower B Q) (hu : starts u w) :
    act B Q u j = u j * total B (fun a => Q a a) := by
  unfold act
  rw [← total_scale]
  apply congr_total
  intro a ha
  rw [← delta B a (u j*Q a a) nd ha]
  apply congr_total
  intro b hb
  by_cases h : a=b
  · subst b; simp [Int.mul_comm]
  · rw [if_neg h]
    by_cases h' : a < b
    · rw [ht a ha b hb h',Int.zero_mul]
    · rw [hu (j-(a-b)) (by omega),Int.mul_zero]

def foldMasks (u : V) : List (List Int × M) → V
  | [] => u
  | (B,Q)::rest => foldMasks (act B Q u) rest

def product : List Int → Int
  | [] => 1
  | x :: xs => x * product xs

theorem first_coeff (F : List (List Int × M)) (w j : Int) (hj : j ≤ w)
    (ok : ∀ z ∈ F, z.1.Nodup ∧ lower z.1 z.2) (u : V) (hu : starts u w) :
    foldMasks u F j = u j * product (F.map (fun z => total z.1 (fun a => z.2 a a))) := by
  induction F generalizing u with
  | nil => simp [foldMasks,product]
  | cons z F ih =>
    obtain ⟨B,Q⟩ := z
    obtain ⟨nd,ht⟩ := ok (B,Q) (by simp)
    have hs : starts (act B Q u) w := by
      intro i hi
      rw [leading B Q u w i (by omega) nd ht hu, hu i hi, Int.zero_mul]
    rw [foldMasks,ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)) _ hs,
        leading B Q u w j hj nd ht hu,List.map_cons,product,Int.mul_assoc]

#print axioms congr_total
#print axioms total_add
#print axioms total_scale
#print axioms total_zero
#print axioms delta
#print axioms exchange
#print axioms expand
#print axioms energy
#print axioms unit_energy
#print axioms leading
#print axioms first_coeff
end Mask
