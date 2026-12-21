import Prelude hiding (lookup)


-- A1
type Environment = [(String, Expr)]

data Expr
  = Var String
  | Lam String Expr
  | App Expr Expr
  | Cl String Expr Environment
  | Zero
  | Succ Expr
  deriving (Eq, Show, Read)

lookup :: String -> Environment -> Maybe Expr
lookup _ [] = Nothing
lookup name ((var, val) : rest)
  | name == var = Just val
  | otherwise = lookup name rest


-- A2
-- frames mirror [_ e, env], [v _], and [Succ _]
data Frame
  = HoleApp Expr Environment
  | AppHole Expr
  | SuccHole
  deriving (Eq, Show, Read)

type Continuation = [Frame]
type Configuration = (Expr, Environment, Continuation)


-- A3 & A6
-- prepend so newer bindings shadow outer ones
extendEnv :: String -> Expr -> Environment -> Environment
extendEnv name val env = (name, val) : env

isNat :: Expr -> Bool
isNat Zero = True
isNat (Succ expr) = isNat expr
isNat _ = False

isValue :: Expr -> Bool
isValue (Cl _ _ _) = True
isValue expr = isNat expr

isTerminated :: Configuration -> Bool
isTerminated (expr, _, []) = isValue expr
isTerminated _ = False

-- R1-R5 for CBV lambda calculus plus Succ frame rules
eval1 :: Configuration -> Configuration
eval1 (Var name, env, cont) =
  case lookup name env of
    Just val -> (val, env, cont)
    Nothing -> error ("Unbound variable: " ++ name)
eval1 (Lam param body, env, cont) =
  (Cl param body env, env, cont)
eval1 (App fn arg, env, cont) =
  (fn, env, HoleApp arg env : cont)
eval1 (Succ expr, env, cont)
  | not (isNat expr) = (expr, env, SuccHole : cont)
eval1 (val, env, [])
  | isValue val = (val, env, [])
eval1 (fn@(Cl _ _ _), _, HoleApp arg env2 : cont) =
  (arg, env2, AppHole fn : cont)
eval1 (argVal, _, AppHole (Cl param body fnEnv) : cont)
  | isValue argVal = (body, extendEnv param argVal fnEnv, cont)
eval1 (numVal, env, SuccHole : cont)
  | isNat numVal = (Succ numVal, env, cont)
eval1 (_, _, HoleApp _ _ : _) =
  error "Reduction error: cannot apply non-function value"
eval1 (_, _, AppHole _ : _) =
  error "Reduction error: cannot apply non-closure expression"
eval1 (_, _, SuccHole : _) =
  error "Reduction error: Succ expects a natural number"
eval1 _ =
  error "Reduction error: invalid configuration"


-- A4
-- unwrap closures back to Lam terms while avoiding capture
unwrapExpr :: Expr -> Expr
unwrapExpr (Cl param body env) = applyEnv env (Lam param body)
unwrapExpr (Succ expr) = Succ (unwrapExpr expr)
unwrapExpr expr = expr

applyEnv :: Environment -> Expr -> Expr
applyEnv _ Zero = Zero
applyEnv env (Succ expr) = Succ (applyEnv env expr)
applyEnv env (App e1 e2) = App (applyEnv env e1) (applyEnv env e2)
applyEnv env (Var name) =
  case lookup name env of
    Just val -> unwrapExpr val
    Nothing -> Var name
applyEnv _ cl@(Cl _ _ _) = unwrapExpr cl
applyEnv env (Lam param body)
  | param `elem` capturedVars =
      Lam param' (applyEnv (extendEnv param (Var param') env') body)
  | otherwise = Lam param (applyEnv env' body)
  where
    env' = [ pair | pair <- env, fst pair /= param ]
    bodyFree = [ v | v <- freeVars body, v /= param ]
    capturedVars =
      [ v
      | (k, val) <- env',
        k `elem` bodyFree,
        v <- freeVars (unwrapExpr val)
      ]
    param' = freshVar param (param : bodyFree ++ capturedVars)

freeVars :: Expr -> [String]
freeVars (Var name) = [name]
freeVars (Lam param body) = [ v | v <- freeVars body, v /= param ]
freeVars (App e1 e2) = freeVars e1 ++ freeVars e2
freeVars (Cl param body env) =
  freeVars (applyEnv env (Lam param body))
freeVars Zero = []
freeVars (Succ expr) = freeVars expr

freshVar :: String -> [String] -> String
freshVar name used
  | name `elem` used = freshVar (name ++ "'") used
  | otherwise = name

eval :: Expr -> Expr
eval expr = unwrapExpr (run (expr, [], []))
  where
    run cfg@(ctrl, _, _)
      | isTerminated cfg = ctrl
      | otherwise = run (eval1 cfg)
