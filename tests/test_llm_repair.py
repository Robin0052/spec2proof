import json
import unittest

from spec2proof.llm import LLMConfig, LLMTranslator


class TestRepairLoop(unittest.TestCase):
    def test_buggy_then_fixed(self):
        calls = {"n": 0}

        def fake_transport(messages, model):
            calls["n"] += 1
            if calls["n"] == 1:
                # buggy: claims x*x-5 >= 0 for all x (false at x=0)
                return json.dumps({"name": "f", "args": ["x"], "expr": "x*x-5",
                                   "properties": ["f(x) >= 0"]})
            # second turn must have received the counterexample feedback
            joined = " ".join(m["content"] for m in messages)
            assert "counterexample" in joined.lower()
            return json.dumps({"name": "f", "args": ["x"], "expr": "x*x+5",
                               "properties": ["f(x) >= 0"]})

        cfg = LLMConfig(api_key="test-key")
        out = LLMTranslator(cfg, transport=fake_transport).translate_with_repair(
            "f(x) = x*x + 5, which is always non-negative", max_attempts=3)
        self.assertEqual(out["attempts"], 2)
        self.assertEqual(out["check"].status, "proven")
        self.assertEqual(out["python_fn"](3), 14)

    def test_gives_up_after_max_attempts(self):
        def always_bad(messages, model):
            return json.dumps({"name": "f", "args": ["x"], "expr": "x",
                               "properties": ["f(x) >= 0"]})

        cfg = LLMConfig(api_key="test-key")
        with self.assertRaises(RuntimeError):
            LLMTranslator(cfg, transport=always_bad).translate_with_repair(
                "f(x) = x", max_attempts=2)

    def test_no_config_without_key(self):
        import os
        saved = {k: os.environ.pop(k) for k in list(os.environ)
                 if k in ("SPEC2PROOF_LLM_API_KEY", "OPENAI_API_KEY")}
        try:
            self.assertIsNone(LLMConfig.from_env())
        finally:
            os.environ.update(saved)


if __name__ == "__main__":
    unittest.main()
