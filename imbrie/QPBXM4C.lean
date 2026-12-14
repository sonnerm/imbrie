import imbrie.QPBXWO3
import imbrie.QPT2Code

/-! # QPBXM4C · CODE (M4): `QPBXW3.CodeCountStmt`

`QPT2Code.compile` is injective on word-only flows (unique parse, prefix-free), then `parseAll_assemble`,
`assemble_le`, and the count of bit strings of length at most `ℓ`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open QPT2Code

namespace QPBXM4C

theorem rows_inj : ∀ (rows rows' : List (ℕ × ℤ × ℕ)) (r r' : List QPT2Cat.Op),
    rowOps rows ++ (QPT2Cat.Op.ret :: r) = rowOps rows' ++ (QPT2Cat.Op.ret :: r') →
    rows = rows' ∧ r = r'
  | [], [], r, r', h => by simpa [rowOps] using h
  | [], x :: xs, r, r', h => by simp [rowOps] at h
  | x :: xs, [], r, r', h => by simp [rowOps] at h
  | x :: xs, y :: ys, r, r', h => by
    simp only [rowOps, List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := rows_inj xs ys r r' (by simpa [rowOps] using h2)
    obtain ⟨a, b⟩ := this
    refine ⟨?_, b⟩
    obtain ⟨t, lo, len⟩ := x
    obtain ⟨t', lo', len'⟩ := y
    simp only [QPT2Cat.Op.row.injEq] at h1
    obtain ⟨e1, e2, e3⟩ := h1
    subst e1 e2 e3
    rw [a]

theorem compile_head (f : Flow) : ∃ r, QPT2Code.compile f = QPT2Cat.Op.push :: r := by
  cases f <;> simp [QPT2Code.compile]

mutual
theorem pf : ∀ (f g : Flow) (r r' : List QPT2Cat.Op), QPBXW3.WordFlow f → QPBXW3.WordFlow g →
    QPT2Code.compile f ++ r = QPT2Code.compile g ++ r' → f = g ∧ r = r'
  | .port d q, g, r, r', hf, hg, h => by
    cases hg with
    | port d' q' => simp [QPT2Code.compile] at h; obtain ⟨rfl, rfl, c⟩ := h; exact ⟨rfl, c⟩
    | node d' kids' rows' hk => simp [QPT2Code.compile, Kind.pre] at h
  | .node d k kids rows, g, r, r', hf, hg, h => by
    cases hf with
    | node _ _ _ hk =>
    cases hg with
    | port d' q' => simp [QPT2Code.compile, Kind.pre] at h
    | node d' kids' rows' hk' =>
      simp only [QPT2Code.compile, Kind.pre, Kind.post, List.nil_append, List.append_nil,
        List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hd, h⟩ := h
      have hd : d = d' := by simpa using hd
      subst hd
      have := pl kids kids' rows rows' r r' hk hk' (by simpa [rowOps, List.append_assoc] using h)
      obtain ⟨a, b, c⟩ := this
      subst a b
      exact ⟨rfl, c⟩

theorem pl : ∀ (kids kids' : List Flow) (rows rows' : List (ℕ × ℤ × ℕ))
    (r r' : List QPT2Cat.Op), (∀ f ∈ kids, QPBXW3.WordFlow f) → (∀ f ∈ kids', QPBXW3.WordFlow f) →
    compileL kids ++ (rowOps rows ++ (QPT2Cat.Op.ret :: r)) =
      compileL kids' ++ (rowOps rows' ++ (QPT2Cat.Op.ret :: r')) →
    kids = kids' ∧ rows = rows' ∧ r = r'
  | [], [], rows, rows', r, r', _, _, h => by
    simp only [compileL, List.nil_append] at h
    obtain ⟨a, b⟩ := rows_inj _ _ _ _ h
    exact ⟨rfl, a, b⟩
  | [], f :: fs, rows, rows', r, r', _, _, h => by
    obtain ⟨t, ht⟩ := compile_head f
    cases rows <;> simp [compileL, rowOps, ht] at h
  | f :: fs, [], rows, rows', r, r', _, _, h => by
    obtain ⟨t, ht⟩ := compile_head f
    cases rows' <;> simp [compileL, rowOps, ht] at h
  | f :: fs, g :: gs, rows, rows', r, r', hk, hk', h => by
    simp only [compileL, List.append_assoc] at h
    obtain ⟨a, b⟩ := pf f g _ _ (hk f (by simp)) (hk' g (by simp)) h
    subst a
    obtain ⟨c, d, e⟩ := pl fs gs rows rows' r r' (fun x hx => hk x (by simp [hx]))
      (fun x hx => hk' x (by simp [hx])) b
    subst c
    exact ⟨rfl, d, e⟩
end

theorem compile_inj {f g : Flow} (hf : QPBXW3.WordFlow f) (hg : QPBXW3.WordFlow g)
    (h : QPT2Code.compile f = QPT2Code.compile g) : f = g :=
  (pf f g [] [] hf hg (by simpa using h)).1

/-- Bit strings of length at most `n`. -/
def B : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => insert [] ((B n).image (List.cons true) ∪ (B n).image (List.cons false))

theorem B_card : ∀ n, (B n).card + 1 ≤ 2 ^ (n + 1)
  | 0 => by simp [B]
  | n + 1 => by
    have ih := B_card n
    have h1 : (B (n + 1)).card ≤ 1 + ((B n).card + (B n).card) := by
      calc (B (n + 1)).card ≤ ((B n).image (List.cons true) ∪ (B n).image (List.cons false)).card + 1 := by
            rw [B]; exact Finset.card_insert_le _ _
        _ ≤ ((B n).image (List.cons true)).card + ((B n).image (List.cons false)).card + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ (B n).card + (B n).card + 1 :=
            Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
        _ = 1 + ((B n).card + (B n).card) := by ring
    rw [pow_succ]
    rw [pow_succ] at ih
    omega

theorem mem_B : ∀ (w : List Bool) (n : ℕ), w.length ≤ n → w ∈ B n
  | [], 0, _ => by simp [B]
  | b :: w, 0, h => by simp at h
  | [], n + 1, _ => by simp [B]
  | b :: w, n + 1, h => by
    have := mem_B w n (by simpa using h)
    rw [B]
    refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
    cases b
    · exact Or.inr (Finset.mem_image.mpr ⟨w, this, rfl⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨w, this, rfl⟩)

theorem hCodeCount : QPBXW3.CodeCountStmt := by
  intro ts pv a b w hnd hts
  have hcard : ts.length = ts.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  set ℓ := 20 * a + 2 * b + 3 * w with hℓ
  have hmap : ∀ T ∈ ts.toFinset, (QPT2Cat.assemble (QPT2Code.compile T.flow)) ∈ B ℓ := by
    intro T hT
    have hT := hts T (List.mem_toFinset.mp hT)
    obtain ⟨_, _, h1, h2, h3⟩ := hT
    apply mem_B
    refine (assemble_le _).trans ?_
    omega
  have hinj : Set.InjOn (fun T : Term => QPT2Cat.assemble (QPT2Code.compile T.flow)) (ts.toFinset : Set Term) := by
    intro T hT T' hT' h
    have hT := hts T (List.mem_toFinset.mp hT)
    have hT' := hts T' (List.mem_toFinset.mp hT')
    have h' : QPT2Code.compile T.flow = QPT2Code.compile T'.flow := by
      have := congrArg QPT2Cat.parseAll h
      rw [QPT2Cat.parseAll_assemble, QPT2Cat.parseAll_assemble] at this
      exact Option.some.inj this
    have hfl := compile_inj hT.2.1 hT'.2.1 h'
    have hp : T.piv = T'.piv := hT.1.trans hT'.1.symm
    cases T; cases T'
    simp only [] at hfl hp
    subst hfl hp
    rfl
  have := Finset.card_le_card_of_injOn _ hmap hinj
  have h2 := B_card ℓ
  rw [hcard]
  omega

end QPBXM4C
