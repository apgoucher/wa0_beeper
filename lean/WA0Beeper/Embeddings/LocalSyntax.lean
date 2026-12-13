import WA0Beeper.Theory.VonNeumannArithmetic

/-! The local embedding predicate as a pure formula, parametric in
the four predicates for its constituent data. -/

namespace WA0Beeper.DoughertyJech.Embeddings
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (Holds rename holds_rename two three)

variable {V : Type}

def LocalData (m : V → V → Prop) (window : HF.Formula 1) (cert restrict : HF.Formula 3)
    (level : HF.Formula 2) (t z α r : V) : Prop :=
  ∃ U W g s, Holds m window (fun _ => U) ∧ Holds m window (fun _ => W) ∧
    Holds m cert (three U W g) ∧ Holds m level (two s α) ∧ m s U ∧ m z U ∧
    Holds m restrict (three g t r)

def localDataFormula (window : HF.Formula 1) (cert restrict : HF.Formula 3)
    (level : HF.Formula 2) : HF.Formula 4 :=
  -- After binding the witnesses the slots are [s, g, W, U, r, α, t, z].
  let body : HF.Formula 8 :=
    andF (rename (fun _ => 3) window) (andF (rename (fun _ => 2) window)
      (andF (rename (three 3 2 1) cert) (andF (rename (two 0 5) level)
        (andF (.mem 0 3) (andF (.mem 7 3) (rename (three 1 6 4) restrict))))))
  ex (ex (ex (ex body)))

theorem localData_spec {m : V → V → Prop} (window : HF.Formula 1)
    (cert restrict : HF.Formula 3) (level : HF.Formula 2) (t z α r : V) :
    Holds m (localDataFormula window cert restrict level) (Fin.cases r (three α t z)) ↔
      LocalData m window cert restrict level t z α r := by
  have pair (f : Fin 8 → V) (x y) : f ∘ two x y = two (f x) (f y) :=
    funext (Fin.cases rfl fun _ => rfl)
  have triple (f : Fin 8 → V) (x y z) : f ∘ three x y z = three (f x) (f y) (f z) :=
    funext (Fin.cases rfl fun i => congrFun (pair f y z) i)
  simp only [localDataFormula,eval_ex,eval_and,eval_mem,holds_rename,triple,pair]
  rfl

end WA0Beeper.DoughertyJech.Embeddings
