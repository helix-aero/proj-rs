// Rebuilds the pinned "Tableau des agents" issue: one Mermaid graph of the agent issues by stage.
const STAGES = [
  ['agent:spec', 'Spec en cours'],
  ['agent:spec-a-relire', 'Spec à relire'],
  ['agent:go', 'Implémentation'],
  ['agent:pr-prete', 'PR prête'],
  ['agent:bloque', 'Bloqué'],
];
const BOARD_LABEL = 'agent:tableau';
const TITLE = 'Tableau des agents';

function stageOf(issue) {
  const names = issue.labels.map((l) => (typeof l === 'string' ? l : l.name));
  for (let i = STAGES.length - 1; i >= 0; i--) {
    if (names.includes(STAGES[i][0])) return i;
  }
  return -1;
}

function quote(text) {
  return text.replace(/["\[\]{}()<>#]/g, ' ').slice(0, 48);
}

function render(issues, prs, runUrl) {
  const lines = ['```mermaid', 'flowchart LR'];
  STAGES.forEach(([, label], i) => {
    lines.push(`  subgraph S${i}["${label}"]`);
    const here = issues.filter((it) => stageOf(it) === i);
    if (here.length === 0) lines.push(`    E${i}[" "]:::empty`);
    for (const it of here) {
      const pr = prs.get(it.number);
      const suffix = pr ? ` · PR ${pr.number}` : '';
      lines.push(`    I${it.number}["${it.number} ${quote(it.title)}${suffix}"]`);
    }
    lines.push('  end');
  });
  lines.push('  S0 --> S1 --> S2 --> S3');
  lines.push('  S2 -.-> S4');
  lines.push('  classDef empty fill:none,stroke:none');
  lines.push('```');
  lines.push('');
  lines.push('| Issue | Étape | PR |');
  lines.push('|---|---|---|');
  for (const it of issues) {
    const s = stageOf(it);
    if (s < 0) continue;
    const pr = prs.get(it.number);
    lines.push(`| #${it.number} ${it.title.replace(/\|/g, '/')} | ${STAGES[s][1]} | ${pr ? `#${pr.number}` : ''} |`);
  }
  lines.push('');
  lines.push(`Mis à jour par ${runUrl}. Généré, ne pas éditer.`);
  return lines.join('\n');
}

module.exports = async ({ github, context }) => {
  const { owner, repo } = context.repo;
  const issues = (
    await github.paginate(github.rest.issues.listForRepo, { owner, repo, state: 'open', per_page: 100 })
  ).filter((it) => !it.pull_request && stageOf(it) >= 0);
  const prs = new Map();
  const open = await github.paginate(github.rest.pulls.list, { owner, repo, state: 'open', per_page: 100 });
  for (const pr of open) {
    const m = /^claude\/issue-(\d+)-/.exec(pr.head.ref);
    if (m) prs.set(Number(m[1]), pr);
  }
  const runUrl = `${context.serverUrl}/${owner}/${repo}/actions/runs/${context.runId}`;
  const body = render(issues, prs, runUrl);
  const boards = await github.rest.issues.listForRepo({ owner, repo, labels: BOARD_LABEL, state: 'open' });
  if (boards.data.length > 0) {
    await github.rest.issues.update({ owner, repo, issue_number: boards.data[0].number, body });
  } else {
    await github.rest.issues.create({ owner, repo, title: TITLE, body, labels: [BOARD_LABEL] });
  }
};

module.exports.render = render;
module.exports.STAGES = STAGES;
