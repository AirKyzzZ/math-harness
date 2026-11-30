import json
import re
import stat
from pathlib import Path

REMOTE_LEAN_TOOLS = "lean_leansearch,lean_loogle,lean_leanfinder,lean_hammer_premise"
READ_ONLY = stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH


def _lakefile_with_shared_packages(template: Path, packages: str) -> str:
    text = (template / "lakefile.toml").read_text()
    line = f"packagesDir = {json.dumps(packages)}"
    return re.sub(r"^(name\s*=.*)$", lambda m: f"{m.group(1)}\n{line}", text, count=1, flags=re.M)


def _manifest_with_shared_packages(template: Path, packages: str) -> str:
    manifest = json.loads((template / "lake-manifest.json").read_text())
    # lake trusts the manifest's packagesDir over the lakefile's and re-clones when they differ
    manifest["packagesDir"] = packages
    return json.dumps(manifest, indent=1)


def prepare_attempt(
    template: Path,
    attempt: Path,
    challenge: str,
    challenge_neg: str | None,
    seed: dict[str, str],
    prompt: str,
) -> Path:
    attempt.mkdir(parents=True)
    packages = (template / ".lake" / "packages").resolve().as_posix()
    (attempt / "lean-toolchain").write_text((template / "lean-toolchain").read_text())
    (attempt / "lakefile.toml").write_text(_lakefile_with_shared_packages(template, packages))
    (attempt / "lake-manifest.json").write_text(_manifest_with_shared_packages(template, packages))
    pairs = [("Challenge.lean", "Solution.lean", challenge)]
    if challenge_neg:
        pairs.append(("ChallengeNeg.lean", "SolutionNeg.lean", challenge_neg))
    for challenge_name, solution_name, text in pairs:
        frozen = attempt / challenge_name
        frozen.write_text(text, encoding="utf-8")
        frozen.chmod(READ_ONLY)
        (attempt / solution_name).write_text(seed.get(solution_name, text), encoding="utf-8")
    (attempt / "NOTES.md").write_text(seed.get("NOTES.md", ""), encoding="utf-8")
    (attempt / "PROMPT.md").write_text(prompt, encoding="utf-8")
    mcp = {"mcpServers": {"lean": {"command": "uvx", "args": ["lean-lsp-mcp", "--lean-project-path", ".", "--disable-tools", REMOTE_LEAN_TOOLS]}}}
    (attempt / ".mcp.json").write_text(json.dumps(mcp, indent=2))
    return attempt


def collect_seed(attempt: Path) -> dict[str, str]:
    return {
        name: (attempt / name).read_text(encoding="utf-8")
        for name in ("Solution.lean", "SolutionNeg.lean", "NOTES.md")
        if (attempt / name).is_file()
    }
