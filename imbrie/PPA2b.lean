import imbrie.PPLemmas
import imbrie.PPA2
import imbrie.PPA4d

/-!
# PPA2b: a current core whose frozen guard meets a candidate lies in it (`rule_spec.md` 5.4 A)
-/

namespace PP.A2b

open PP

/-- `K ⊆ S`, `S` meets `B` ⇒ the gap between `B` and `K` is at most `|S|`. -/
theorem gap_le_len_of_meets (B K S : Iv) (hK : K.Sub S) (hS : S.Meets B) :
    B.gap K ≤ S.len := by
  have := B.le
  have := K.le
  have := S.le
  unfold Iv.Sub at hK
  unfold Iv.Meets at hS
  unfold Iv.gap Iv.len
  omega

/-- A2b (`rule_spec.md` 5.4 A): a current core whose frozen guard meets a candidate lies in it. -/
theorem core_of_guard_meets (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (C B : Iv) (h : R.cand (par.cfg k) C = .ok B) :
    ∀ P ∈ R.cores, P.guard.Meets B → P.iv.Sub B := by
  intro P hP hm
  by_contra hns
  have hfar := (A4d.cand_closed (par.cfg k) R C B h).1 P hP hns
  apply hfar
  obtain ⟨hsub, hlen⟩ := hWF.k3 P hP
  have hgap := gap_le_len_of_meets B P.iv P.guard hsub hm
  obtain ⟨j, hj1, _, hj⟩ := hWF.tag_sched P hP
  have ht : 1 ≤ P.tag := by rw [hj]; exact par.a_pos j
  have hb := A4d.sep_big par k P.tag ht
  have h1 : (B.gap P.iv : ℝ) ≤ P.guard.len := by exact_mod_cast hgap
  have h2 : (B.gap P.iv : ℝ) < ((par.cfg k).sep P.tag : ℝ) + 1 := by
    linarith [hb.1, hb.2]
  have h3 : B.gap P.iv < (par.cfg k).sep P.tag + 1 := by exact_mod_cast h2
  omega

/-- A commit: every birth `B` of the round and every stored core whose frozen guard meets `B`
lies in `B`. -/
theorem commit_core_of_guard_meets (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    ∀ C B S, Event.birth C B S ∈ evs → ∀ P ∈ R.cores, P.guard.Meets B → P.iv.Sub B := by
  have _ := hS
  have _ := hO
  intro C B S hb
  rcases A4d.commit_data (par.cfg k) o R R' evs h with ⟨_, _, rfl⟩ | ⟨cs, _, he, hPQ, _⟩
  · simp at hb
  · rw [he] at hb
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hb
    simp only [Event.birth.injEq] at hqe
    obtain ⟨rfl, rfl, _⟩ := hqe
    exact core_of_guard_meets par k R hWF q.1 q.2 (hPQ q hq).1

/-- The candidate contains its waiting interval. -/
theorem cand_contains (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (C B : Iv) (h : R.cand (par.cfg k) C = .ok B) : C.Sub B := by
  have hcore : ∀ P ∈ R.cores, R.NoCut P.iv := fun P hP => A2_core_noCut par R hWF.k1 P hP
  have hs := A2.closureLoop_spec (par.cfg k) R
    (sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv))
    (preimage R.cells C (par.cfg k).collar) hcore R.cores.length
    (preimage R.cells C (par.cfg k).collar) none none (by simp) (by simp)
  have hu := unionOfCells_preimage R.cells hWF.cells_disjoint C (par.cfg k).collar
  have hB0 : R.NoCut (preimage R.cells C (par.cfg k).collar) :=
    A2.A2_unionOfCells_noCut' R hWF.k2 _ hu.1
  unfold Reg.cand at h
  dsimp only at h
  have h1 := (hs.2 B h hB0).1
  have h2 := (unionOfCells_snap R.cells hWF.cells_disjoint C).2
  exact A2.sub_trans (A2.sub_trans h2 hu.2) h1

end PP.A2b
