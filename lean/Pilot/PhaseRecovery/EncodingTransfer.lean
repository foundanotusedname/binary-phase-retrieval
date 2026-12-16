import Pilot.PhaseRecovery.Encoding
import Pilot.PhaseRecovery.Anchors

/-! Transfer of directed correlations, collision counts and congruence. -/
namespace PhaseRecovery.Encoding
open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable [DecidableEq G] [DecidableEq H]
variable {S X Z : Finset G} {f : G →+ H}

theorem map_C (hf : Set.InjOn f (sums S)) (hX : X ⊆ S)
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) :
    C (X.image f) (f b - f a) = C X (b - a) := by
  unfold C
  rw [filter_image]
  rw [card_image_of_injOn]
  · congr 1
    refine filter_congr fun x hx => ?_
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := mem_image.mp hm
      have h : f y + f a = f x + f b := by rw [he]; abel
      have h' := (map_pair_eq hf (hX hy) ha (hX hx) hb).mp h
      rw [show x + (b - a) = y from by rw [← add_sub_assoc, ← h', add_sub_cancel_right]]
      exact hy
    · intro hm
      apply mem_image.mpr
      exact ⟨_,hm, by rw [map_add, map_sub]⟩
  · exact fun _ hx _ hy h => map_inj hf (hX (mem_filter.mp hx).1) (hX (mem_filter.mp hy).1) h

theorem map_E (hf : Set.InjOn f (sums S)) (hX : X ⊆ S) :
    E (X.image f) = E X := by
  have inj : ∀ a ∈ X, ∀ b ∈ X, f a = f b → a = b :=
    fun _ ha _ hb => map_inj hf (hX ha) (hX hb)
  unfold E
  rw [sum_image inj]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun b hb => ?_
  have e : f a = f b ↔ a = b := ⟨inj _ ha _ hb, congrArg f⟩
  simp only [e, map_C hf hX (hX ha) (hX hb)]

omit [DecidableEq G] [DecidableEq H] in
theorem map_triple_eq (hf : Set.InjOn f (sums S)) {a b c e g i : G}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (he : e ∈ S) (hg : g ∈ S) (hi : i ∈ S) :
    f a + f b + f c = f e + f g + f i ↔ a + b + c = e + g + i := by
  simp only [← map_add]
  exact ⟨fun h => hf ⟨_,ha,_,hb,_,hc,rfl⟩ ⟨_,he,_,hg,_,hi,rfl⟩ h, congrArg f⟩

theorem map_M (hf : Set.InjOn f (sums S)) (hX : X ⊆ S) :
    M (X.image f) = M X := by
  have inj : ∀ a ∈ X, ∀ b ∈ X, f a = f b → a = b :=
    fun _ ha _ hb => map_inj hf (hX ha) (hX hb)
  have eq {a b : G} (ha : a ∈ X) (hb : b ∈ X) : f a = f b ↔ a = b :=
    ⟨inj _ ha _ hb, congrArg f⟩
  unfold M collisions triples
  simp only [card_filter, sum_product]
  rw [sum_image inj]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun e he => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun g hg => ?_
  rw [sum_image inj]
  refine sum_congr rfl fun i hi => ?_
  simp only [ts, orbit3, mem_insert, mem_singleton, Prod.mk.injEq,
    map_triple_eq hf (hX ha) (hX hb) (hX hc) (hX he) (hX hg) (hX hi),
    eq he ha, eq he hb, eq he hc, eq hg ha, eq hg hb, eq hg hc,
    eq hi ha, eq hi hb, eq hi hc]

private theorem C_ext_on_pairs {X Z : Finset G}
    (hX : ∀ x ∈ X, ∀ y ∈ X, C X (y-x) = C Z (y-x))
    (hZ : ∀ x ∈ Z, ∀ y ∈ Z, C X (y-x) = C Z (y-x)) :
    C X = C Z := by
  funext t
  have lift {A : Finset G} (h : 0 < C A t) : ∃ x ∈ A, x+t ∈ A := by
    obtain ⟨x,hx⟩ := card_pos.mp h
    exact ⟨x,mem_filter.mp hx⟩
  by_cases hx : 0 < C X t
  · obtain ⟨x,hx,hy⟩ := lift hx
    simpa using hX _ hx _ hy
  by_cases hz : 0 < C Z t
  · obtain ⟨x,hx,hy⟩ := lift hz
    simpa using hZ _ hx _ hy
  omega

theorem map_C_iff (hf : Set.InjOn f (sums S)) (hX : X ⊆ S) (hZ : Z ⊆ S) :
    C (X.image f) = C (Z.image f) ↔ C X = C Z := by
  constructor
  · intro h
    have h' {x y : G} (hx : x ∈ S) (hy : y ∈ S) : C X (y-x) = C Z (y-x) := by
      rw [← map_C hf hX hx hy, ← map_C hf hZ hx hy, h]
    exact C_ext_on_pairs (fun _ hx _ hy => h' (hX hx) (hX hy))
      (fun _ hx _ hy => h' (hZ hx) (hZ hy))
  · intro h
    have h' {A : Finset G} (hA : A ⊆ S) :
        ∀ x ∈ A.image f, ∀ y ∈ A.image f, C (X.image f) (y-x) = C (Z.image f) (y-x) := by
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      rw [map_C hf hX (hA ha) (hA hb), map_C hf hZ (hA ha) (hA hb), h]
    exact C_ext_on_pairs (h' hX) (h' hZ)


private theorem lift_image {g : G → G} {k : H → H}
    (he : X.image f = (Z.image f).image k)
    (hr : ∀ x ∈ X, ∀ z ∈ Z, f x = k (f z) ↔ x = g z) : X = Z.image g := by
  rw [image_image] at he
  ext x
  constructor
  · intro hx
    have hx' := mem_image_of_mem f hx
    rw [he] at hx'
    obtain ⟨z,hz,h⟩ := mem_image.mp hx'
    exact mem_image.mpr ⟨z,hz,((hr x hx z hz).mp h.symm).symm⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have hz' := mem_image_of_mem (k ∘ f) hz
    rw [← he] at hz'
    obtain ⟨x,hx,h⟩ := mem_image.mp hz'
    rwa [← (hr x hx z hz).mp h]

theorem map_congruent_iff (hf : Set.InjOn f (sums S)) (hX : X ⊆ S) (hZ : Z ⊆ S) :
    Congruent (X.image f) (Z.image f) ↔ Congruent X Z := by
  constructor
  · rintro ⟨w,h⟩
    rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀,hz₀⟩
    · have hx : X = ∅ := by rcases h with h | h <;> simpa using h
      exact ⟨0, .inl (by simp [hx])⟩
    have hz := mem_image_of_mem f hz₀
    rcases h with h | h
    · have hw : w + f z₀ ∈ X.image f := by
        rw [h]
        exact mem_image_of_mem (fun z => w+z) hz
      obtain ⟨x₀,hx₀,he⟩ := mem_image.mp hw
      refine ⟨x₀-z₀, .inl (lift_image h ?_)⟩
      intro x hx z hz'
      have ea := map_pair_eq hf (hX hx) (hZ hz₀) (hX hx₀) (hZ hz')
      rw [he, add_right_comm w] at ea
      simp only [add_left_inj] at ea
      rw [ea, show x₀-z₀+z = x₀+z-z₀ by abel, eq_sub_iff_add_eq]
    · have hw : w - f z₀ ∈ X.image f := by
        rw [h]
        exact mem_image_of_mem (fun z => w-z) hz
      obtain ⟨x₀,hx₀,he⟩ := mem_image.mp hw
      refine ⟨x₀+z₀, .inr (lift_image h ?_)⟩
      intro x hx z hz'
      have ea := map_pair_eq hf (hX hx) (hZ hz') (hX hx₀) (hZ hz₀)
      rw [he, sub_add_cancel] at ea
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ea]
  · rintro ⟨w,h|h⟩
    · exact ⟨f w, .inl (by simp [h, image_image, Function.comp_def])⟩
    · exact ⟨f w, .inr (by simp [h, image_image, Function.comp_def])⟩

variable {d : ℕ}

/-- A single radix works for both sets and all their three-term collisions. -/
theorem code_transfer (X Z : Finset (Fin d → ℤ)) :
    let p := code (d := d) (radius (X ∪ Z))
    (X.image p).card = X.card ∧ E (X.image p) = E X ∧ M (X.image p) = M X ∧
      (C (X.image p) = C (Z.image p) ↔ C X = C Z) ∧
      (Congruent (X.image p) (Z.image p) ↔ Congruent X Z) := by
  let S := X ∪ Z
  have hf := code_inj_sums (radius_pos S) (box_radius S)
  have hX : X ⊆ S := subset_union_left
  have hZ : Z ⊆ S := subset_union_right
  exact ⟨card_image_of_injOn (fun _ hx _ hy => map_inj hf (hX hx) (hX hy)),
    map_E hf hX, map_M hf hX, map_C_iff hf hX hZ, map_congruent_iff hf hX hZ⟩

/-- Uniqueness transfers for every threshold predicate on the three counts.
The conclusion concerns mathematical uniqueness only. -/
theorem dimension_iff (hd : 0 < d) (P : ℕ → ℕ → ℕ → Prop) :
    (∀ X Z : Finset (Fin d → ℤ), P X.card (E X) (M X) → C X = C Z → Congruent X Z) ↔
    (∀ X Z : Finset ℤ, P X.card (E X) (M X) → C X = C Z → Congruent X Z) := by
  constructor
  · intro h X Z hp he
    let i : Fin d := ⟨0,hd⟩
    have hf := (axis_injective i).injOn (s := sums (X ∪ Z))
    have hX : X ⊆ X ∪ Z := subset_union_left
    have hZ : Z ⊆ X ∪ Z := subset_union_right
    apply (map_congruent_iff hf hX hZ).mp
    apply h _ _ _ ((map_C_iff hf hX hZ).mpr he)
    rw [card_image_of_injOn (axis_injective i).injOn, map_E hf hX, map_M hf hX]
    exact hp
  · intro h X Z hp he
    obtain ⟨hc,he',hm,ht,hg⟩ := code_transfer X Z
    apply hg.mp
    apply h _ _ _ (ht.mpr he)
    rwa [hc,he',hm]


/-- An implementation of the finite dictionary lookup for normalized sets. -/
def decode (f : G →+ H) (S : Finset G) (Y : Finset H) := S.filter (fun z => f z ∈ Y)

theorem map_supp (X : Finset G) (f : G →+ H) : supp (X.image f) = (supp X).image f := by
  ext u
  constructor
  · intro hu
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,pair_diff hx hy,map_sub _ _ _⟩
  · intro hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hv
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    rw [map_sub]
    exact pair_diff (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

omit [DecidableEq H] in
theorem anchored_subset (hX : 0 ∈ X) : X ⊆ supp X := by
  intro x hx
  simpa using pair_diff hX hx

theorem decode_solution (hf : Set.InjOn f (sums (supp X))) (hX : 0 ∈ X)
    {Y : Finset H} (hY : 0 ∈ Y) (he : C (X.image f) = C Y) :
    let Z := decode f (supp X) Y
    0 ∈ Z ∧ Z.image f = Y ∧ C X = C Z ∧ (Congruent X Z ↔ Congruent (X.image f) Y) := by
  let Z := decode f (supp X) Y
  have hZ : Z ⊆ supp X := filter_subset _ _
  have h0 : 0 ∈ Z := mem_filter.mpr ⟨anchored_subset hX hX,by rwa [map_zero]⟩
  have hy : Y ⊆ (supp X).image f := by
    rw [← map_supp, same_supp he]
    exact anchored_subset hY
  have hm : Z.image f = Y := by
    ext t
    constructor
    · intro ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp ha).2
    · intro ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hy ht)
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨ha,ht⟩,rfl⟩
  refine ⟨h0,hm,(map_C_iff hf (anchored_subset hX) hZ).mp (by rwa [hm]),?_⟩
  simpa only [hm] using (map_congruent_iff hf (anchored_subset hX) hZ).symm

/-- Decoding with a base depending only on the input difference support. -/
theorem decode_code {X : Finset (Fin d → ℤ)} (hX : 0 ∈ X) {Y : Finset ℤ} (hY : 0 ∈ Y)
    (he : C (X.image (code (radius (supp X)))) = C Y) :
    let f := code (d := d) (radius (supp X))
    let Z := decode f (supp X) Y
    0 ∈ Z ∧ Z.image f = Y ∧ C X = C Z ∧ (Congruent X Z ↔ Congruent (X.image f) Y) :=
  decode_solution (code_inj_sums (radius_pos _) (box_radius _)) hX hY he

/-- Reverse decoding on the chosen coordinate axis. -/
theorem decode_axis (i : Fin d) {X : Finset ℤ} (hX : 0 ∈ X)
    {Y : Finset (Fin d → ℤ)} (hY : 0 ∈ Y) (he : C (X.image (axis i)) = C Y) :
    let Z := decode (axis i) (supp X) Y
    0 ∈ Z ∧ Z.image (axis i) = Y ∧ C X = C Z ∧ (Congruent X Z ↔ Congruent (X.image (axis i)) Y) :=
  decode_solution (axis_injective i).injOn hX hY he


theorem map_table (hf : Set.InjOn f (sums (supp X))) (hX : 0 ∈ X) (t : G) (ht : t ∈ supp X) :
    C (X.image f) (f t) = C X t := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  rw [map_sub]
  exact map_C hf (anchored_subset hX) (anchored_subset hX ha) (anchored_subset hX hb)

/-- Transport the *input* directed table. Each key occurs once, and no keys
outside this image have positive count. -/
theorem code_table {X : Finset (Fin d → ℤ)} (hX : 0 ∈ X) :
    let S := supp X
    let f := code (d := d) (radius S)
    Set.InjOn f ↑S ∧ supp (X.image f) = S.image f ∧
      ∀ t ∈ S, C (X.image f) (f t) = C X t := by
  have hf := code_inj_sums (radius_pos (supp X)) (box_radius _)
  exact ⟨map_inj hf, map_supp X _, map_table hf hX⟩

end PhaseRecovery.Encoding
