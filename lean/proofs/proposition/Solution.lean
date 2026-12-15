import Target

open scoped BigOperators

private theorem braceDaykin_mem {n : ℕ} {Z A : Finset (Fin n)} :
    A ∈ braceDaykin Z ↔ (A ∩ Z).card ≤ 1 := by
  simp [braceDaykin]

private theorem braceDaykin_deficit {n r : ℕ} {Z : Finset (Fin n)}
    (hZ : Z.card = r + 1) : unionDeficitAtLeast (braceDaykin Z) r 1 := by
  classical
  intro A hA
  let restricted := Finset.univ.biUnion (fun i : Fin r => A i ∩ Z)
  have restrictedCard : restricted.card ≤ r := calc
    restricted.card ≤ ∑ i : Fin r, (A i ∩ Z).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ => braceDaykin_mem.mp (hA i)
    _ = r := by simp
  have notFull : Finset.univ.biUnion A ≠ (Finset.univ : Finset (Fin n)) := by
    intro full
    have incl : Z ⊆ restricted := by
      intro x hx
      have hcovered : x ∈ Finset.univ.biUnion A := full ▸ Finset.mem_univ x
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hcovered
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hxi, hx⟩⟩
    have bounds := Finset.card_le_card incl
    omega
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, notFull⟩)
  simpa using lt

private theorem braceDaykin_join {α : Type} [DecidableEq α] [Fintype α]
    {Z S T : Finset α} (hS : S ⊆ Z) (hT : T ⊆ Zᶜ) :
    (S ∪ T) ∩ Z = S ∧ (S ∪ T) \ Z = T := by
  constructor
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hz⟩
      · exact hx
      · exact (Finset.mem_compl.mp (hT hx) hz).elim
    · exact fun hx => ⟨Or.inl hx, hS hx⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hz⟩
      · exact (hz (hS hx)).elim
      · exact hx
    · exact fun hx => ⟨Or.inr hx, Finset.mem_compl.mp (hT hx)⟩

private theorem braceDaykin_split {n : ℕ} (Z : Finset (Fin n)) :
    braceDaykin Z =
      ((insert ∅ (Z.image fun x => {x})) ×ˢ Zᶜ.powerset).image (fun p => p.1 ∪ p.2) := by
  classical
  ext A
  rw [braceDaykin_mem, Finset.mem_image]
  constructor
  · intro hA
    have leftMem : A ∩ Z ∈ insert ∅ (Z.image fun x => {x}) := by
      rcases Nat.eq_zero_or_pos (A ∩ Z).card with hz | hp
      · simp [Finset.card_eq_zero.mp hz]
      · have hOne : (A ∩ Z).card = 1 := by omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hOne
        have hIn : z ∈ A ∩ Z := by rw [hz]; simp
        rw [hz]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hIn).2)
    have rightMem : A \ Z ∈ Zᶜ.powerset := by
      apply Finset.mem_powerset.mpr
      intro x hx
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    refine ⟨(A ∩ Z, A \ Z), Finset.mem_product.mpr ⟨leftMem, rightMem⟩, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ Z <;> simp [hx]
  · rintro ⟨⟨S, T⟩, hST, rfl⟩
    obtain ⟨hS, hT⟩ := Finset.mem_product.mp hST
    change S ∈ insert ∅ (Z.image fun x => {x}) at hS
    change ((S ∪ T) ∩ Z).card ≤ 1
    rcases Finset.mem_insert.mp hS with empty | single
    · subst S
      rw [(braceDaykin_join (Finset.empty_subset Z) (Finset.mem_powerset.mp hT)).1]
      simp
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp single
      rw [(braceDaykin_join (Finset.singleton_subset_iff.mpr hz) (Finset.mem_powerset.mp hT)).1]
      simp

private theorem braceDaykin_card {n r : ℕ} (Z : Finset (Fin n)) (hZ : Z.card = r + 1) :
    (braceDaykin Z).card = (r + 2) * 2 ^ (n - r - 1) := by
  classical
  let inside : Finset (Finset (Fin n)) := insert ∅ (Z.image fun x => {x})
  have insideSubset (S : Finset (Fin n)) (hS : S ∈ inside) : S ⊆ Z := by
    rcases Finset.mem_insert.mp hS with rfl | h
    · exact Finset.empty_subset _
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      exact Finset.singleton_subset_iff.mpr hz
  have inj : Set.InjOn (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2)
      ↑(inside ×ˢ Zᶜ.powerset) := by
    intro p hp q hq eq
    obtain ⟨hpS, hpT⟩ := Finset.mem_product.mp hp
    obtain ⟨hqS, hqT⟩ := Finset.mem_product.mp hq
    have hpJ := braceDaykin_join (insideSubset p.1 hpS) (Finset.mem_powerset.mp hpT)
    have hqJ := braceDaykin_join (insideSubset q.1 hqS) (Finset.mem_powerset.mp hqT)
    change p.1 ∪ p.2 = q.1 ∪ q.2 at eq
    rw [eq] at hpJ
    exact Prod.ext (hpJ.1.symm.trans hqJ.1) (hpJ.2.symm.trans hqJ.2)
  have emptyOutside : (∅ : Finset (Fin n)) ∉ Z.image (fun x => {x}) := by simp
  have insideCard : inside.card = r + 2 := by
    dsimp [inside]
    rw [Finset.card_insert_of_notMem emptyOutside,
      Finset.card_image_of_injective _ Finset.singleton_injective, hZ]
  rw [braceDaykin_split, Finset.card_image_of_injOn inj, Finset.card_product, insideCard,
    Finset.card_powerset, Finset.card_compl, Fintype.card_fin, hZ, Nat.sub_add_eq]

private theorem braceDaykin_degree_in {n : ℕ} (Z : Finset (Fin n)) (x : Fin n) (hx : x ∈ Z) :
    degree (braceDaykin Z) x = 2 ^ Zᶜ.card := by
  classical
  let join (T : Finset (Fin n)) := ({x} : Finset (Fin n)) ∪ T
  have image : (braceDaykin Z).filter (fun A => x ∈ A) = Zᶜ.powerset.image join := by
    ext A
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨mem, hxA⟩
      have hxa : x ∈ A ∩ Z := Finset.mem_inter.mpr ⟨hxA, hx⟩
      have inside : A ∩ Z = {x} := by
        ext y
        exact ⟨fun hy => Finset.mem_singleton.mpr
          (Finset.card_le_one_iff.mp (braceDaykin_mem.mp mem) hy hxa),
          fun hy => Finset.mem_singleton.mp hy ▸ hxa⟩
      have outside : A \ Z ⊆ Zᶜ := by
        intro y hy
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hy).2
      refine ⟨A \ Z, Finset.mem_powerset.mpr outside, ?_⟩
      rw [show join (A \ Z) = (A ∩ Z) ∪ (A \ Z) by simp [join, inside]]
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hz : y ∈ Z <;> simp [hz]
    · rintro ⟨T, hT, rfl⟩
      refine ⟨braceDaykin_mem.mpr ?_, Finset.mem_union_left _ (Finset.mem_singleton_self x)⟩
      rw [show join T ∩ Z = {x} from
        (braceDaykin_join (Finset.singleton_subset_iff.mpr hx) (Finset.mem_powerset.mp hT)).1]
      simp
  have inj : Set.InjOn join ↑(Zᶜ.powerset) := by
    intro T hT U hU eq
    have left : join T \ Z = T :=
      (braceDaykin_join (Finset.singleton_subset_iff.mpr hx) (Finset.mem_powerset.mp hT)).2
    have right : join U \ Z = U :=
      (braceDaykin_join (Finset.singleton_subset_iff.mpr hx) (Finset.mem_powerset.mp hU)).2
    rw [eq] at left
    exact left.symm.trans right
  rw [degree, image, Finset.card_image_of_injOn inj, Finset.card_powerset]

private theorem braceDaykin_degree_out {n : ℕ} (Z : Finset (Fin n)) (x z : Fin n)
    (hx : x ∉ Z) (hz : z ∈ Z) : 2 ^ Zᶜ.card ≤ degree (braceDaykin Z) x := by
  classical
  let pick (T : Finset (Fin n)) : Finset (Fin n) := if x ∈ T then ∅ else {z}
  let join (T : Finset (Fin n)) := pick T ∪ insert x T
  have pickSubset (T : Finset (Fin n)) : pick T ⊆ Z := by
    by_cases h : x ∈ T
    · simp [pick, h]
    · simpa [pick, h] using hz
  have recovered (T : Finset (Fin n)) (hT : T ∈ Zᶜ.powerset) :
      join T ∩ Z = pick T ∧ join T \ Z = insert x T :=
    braceDaykin_join (pickSubset T)
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_compl.mpr hx, Finset.mem_powerset.mp hT⟩)
  rw [← Finset.card_powerset, degree]
  apply Finset.card_le_card_of_injOn join
  · intro T hT
    refine Finset.mem_filter.mpr ⟨braceDaykin_mem.mpr ?_, ?_⟩
    · rw [(recovered T hT).1]
      by_cases h : x ∈ T <;> simp [pick, h]
    · exact Finset.mem_union_right _ (Finset.mem_insert_self x T)
  · intro T hT U hU eq
    obtain ⟨insideT, outsideT⟩ := recovered T hT
    obtain ⟨insideU, outsideU⟩ := recovered U hU
    rw [eq] at insideT outsideT
    have equalChoice := insideT.symm.trans insideU
    have equalOutside := outsideT.symm.trans outsideU
    have sameX : x ∈ T ↔ x ∈ U := by
      by_cases h₁ : x ∈ T <;> by_cases h₂ : x ∈ U <;> simp_all [pick]
    ext y
    by_cases he : y = x
    · simpa [he] using sameX
    · simpa [Finset.mem_insert, he] using (Finset.ext_iff.mp equalOutside y)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n r _ Z hZ
  have cardZComplement : Zᶜ.card = n - r - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hZ, Nat.sub_add_eq]
  refine ⟨braceDaykin_deficit hZ, braceDaykin_card Z hZ, ?_, ?_⟩
  · intro x
    rw [← cardZComplement]
    by_cases h : x ∈ Z
    · exact (braceDaykin_degree_in Z x h).ge
    · have nonempty : Z.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := nonempty
      exact braceDaykin_degree_out Z x z h hz
  · intro x h
    rw [← cardZComplement]
    exact braceDaykin_degree_in Z x h
